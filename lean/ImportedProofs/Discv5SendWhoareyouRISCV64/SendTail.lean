import ImportedProofs.Discv5SendWhoareyouRISCV64.SendProtection

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SendPacket.RISCV64
open Discv5.Action.RISCV64 (bufferLoan capacity used available)
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

open Discv5.Baseline (Region)
open Discv5.Action.RISCV64 (buffer argScratch)
open Discv5.Bucket.RISCV64 (stackPointer savedGpr)
open Discv5.LogDistance.RISCV64 (link)

structure TailPeers (layout : TranslatedMemory) (ordinary : Addr → Prop) where
  branch : Option (PeerWrite layout ordinary)
  queue : Nat → Option (PeerWrite layout ordinary)
  leave : List (Option (PeerWrite layout ordinary))
  ticks : leave.length = 15

def TailPath (binary : Binary) (base : Addr) (layout : TranslatedMemory) (ordinary : Addr → Prop)
    (peers : TailPeers layout ordinary) (start : RegisterMachine) (jump : instruction)
    (trace : Transcript) (epilogue : List instruction) (restores : List (List Access)) (final : RegisterMachine) : Prop :=
  ∃ child resumed,
    ObservedJump layout ordinary base .sendPacket start peers.branch jump child ∧
    child.regs.get? .PC = some (Callee.sendPacket.target binary base) ∧
    link child = Callee.sendPacket.resume base ∧
    ScheduledQueue layout ordinary (Callee.sendPacket.target binary base) child
      ((List.range trace.length).map peers.queue) trace resumed ∧
    resumed.regs.get? .PC = some (Callee.sendPacket.resume base) ∧
    ObservedPath layout ordinary resumed peers.leave epilogue final restores

structure ReadyTail (binary : Binary) (base : Addr) (s current : CPU) (actual : Nat) : Prop where
  image : CallerText binary base s current
  atCall : current.pc = base + BitVec.ofNat 64 Callee.sendPacket.site
  code : ∀ a, TextLoan (Callee.sendPacket.target binary base) a → current.mem.read8 a = s.mem.read8 a
  queue : ∀ a, QueueFootprint s actual a → current.mem.read8 a = s.mem.read8 a
  spills : SpillState s current

theorem leave_ticks (current : CPU) : (Fragment.leave.events current).length = 15 := by rfl

theorem linked_tail {binary : Binary} {base : Addr} {s current : CPU} {p : Placement} {actual : Nat}
    {layout : TranslatedMemory} {m entered : RegisterMachine} {challenge : Challenge}
    (platform : PeerPlatform layout p.ordinary entered s)
    (state : VirtualState layout m current) (system : SystemRegistersAgree entered m)
    (frame : RAMFrame p.ordinary entered m) (rights : SamePermission s current)
    (space : QueueSpace binary base s layout p actual)
    (isolate : QueueIsolation binary base s actual layout)
    (native : QueuePlatform binary base s p actual entered)
    (even : (s.reg 1).toNat % 2 = 0)
    (pre : ReadyTail binary base s current actual)
    (ready : PacketReady current (s.reg 10#5) (s.reg 11#5) challenge)
    (peers : TailPeers layout p.ordinary) :
    ∃ final returned jump trace epilogue restores,
      TailPath binary base layout p.ordinary peers m jump trace epilogue restores final ∧
      trace.length ≤ 18000 ∧ VirtualState layout final returned ∧
      SystemRegistersAgree entered final ∧ RAMFrame p.ordinary entered final ∧
      returned.pc = s.reg 1 ∧ returned.reg 2 = s.reg 2 ∧
      (∀ u ∈ saveLocations, u.1 ≠ 0 → returned.reg u.1 = s.reg u.1) ∧
      QueueResult p s actual challenge final := by
  let next := Callee.sendPacket.enter binary base current
  have sameMem (call : Callee) : (call.enter binary base current).mem = current.mem := rfl
  have encoded : PacketReady next (s.reg 10#5) (s.reg 11#5) challenge := ready.after_link
  have spills : SpillState s next := pre.spills.link .sendPacket binary base
  have atChild (child : RegisterMachine) (v : VirtualState layout child next) :
      QueueStateAtCall s actual p child :=
    queue_at_call space.header space.ctx v encoded.scratch space.mapping space.seeFootprint
      (fun a hit => by dsimp only [next]; rw [sameMem]; exact pre.queue a hit)
  obtain ⟨child, jump, out, trace, jal, childView, sys, ram, inputs, entry, done, bound,
      resume, _, _, _, sent⟩ :=
    linked_send_from_ready (p := p) (actual := actual) platform state system rights frame
      pre.image pre.atCall ready (fun child v sys ram inputs =>
        send_entry space pre.image.alignment native v sys ram ready inputs pre.spills.sp
          (atChild child v) pre.code)
      space.mapping space.record space.ctx space.seeRecord space.seeCtx peers.branch
  have q := atChild child childView
  have ptr := (queue_pointers (s := s) childView encoded spills.sp).1
  have len := inputs.packetLength.symm.trans (wire_size challenge)
  have outside := protected_after_queue space isolate entry ptr q len
  have rightNext : SamePermission s next := by
    intro a
    dsimp only [next]
    rw [sameMem]
    exact rights a
  obtain ⟨queue, final, epilogue, restore, returnedView, stable, metadata, pc, sp, saved, mem⟩ :=
    queue_return platform childView sys ram entry done resume sent (pre.image.after_call .sendPacket)
      rightNext spills.sp (spills.aligned space) even spills.data spills.readable
      (fun i hi => outside _ (.inl ⟨i, hi, rfl⟩))
      (fun u hu i hi => outside _ (.inr (spill_inside space.lower spills.sp u hu i hi)))
      (space.loan ptr q len) ((List.range trace.length).map peers.queue) (by simp)
      peers.leave (peers.ticks.trans (leave_ticks _).symm)
  have observed (a : Addr) (h : (bufferLoan p child).Contains a) : layout.observed a :=
    space.seeQueue a (q.region ▸ h)
  have published := returned_publication entry inputs space.mapping observed sent returnedView mem
  refine ⟨final, _, jump, trace, epilogue, _, ⟨child, _, jal, entry.pc, ?_, queue, ?_, restore⟩,
    bound, returnedView, stable, metadata, pc, sp, saved, queue_result entry inputs q published⟩
  · simp [link, linked_register .sendPacket childView]
  · rw [applyHistory_regs]; exact resume

end Discv5.SendWhoareyou.RISCV64
