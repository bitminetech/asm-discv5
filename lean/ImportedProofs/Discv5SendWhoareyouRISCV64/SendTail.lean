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

theorem Fragment.fixed (f : Fragment) (s : CPU) (r : Reg) (h : r = 3 ∨ r = 4) :
    (f.run s).reg r = s.reg r := by
  have ok : f.code.all (fun op => decide (op.registerTarget ≠ some r)) = true := by
    rcases h with rfl | rfl <;> cases f <;> decide +kernel
  unfold Fragment.run
  generalize f.code = ops at ok ⊢
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at ok
    exact (ih (op.step s) ok.2).trans (op.keeps_register s r ok.1)

structure TailPeers (layout : TranslatedMemory) (ordinary : Addr → Prop) where
  branch : Option (PeerWrite layout ordinary)
  queue : Nat → Option (PeerWrite layout ordinary)
  leave : List (Option (PeerWrite layout ordinary))
  ticks : leave.length = 15

def TailPath (binary : Binary) (base : Addr) (layout : TranslatedMemory) (p : Placement)
    (s : CPU) (actual : Nat) (peers : TailPeers layout p.ordinary) (start : RegisterMachine) (jump : instruction)
    (trace : Transcript) (epilogue : List instruction) (restores : List (List Access)) (final : RegisterMachine) : Prop :=
  ∃ child resumed serial,
    ObservedJump layout p.ordinary s base .sendPacket start peers.branch jump child ∧
    child.regs.get? .PC = some (Callee.sendPacket.target binary base) ∧
    link child = Callee.sendPacket.resume base ∧
    Entry p actual child (Callee.sendPacket.target binary base) ∧
    QueuePointers s child ∧ QueueStateAtCall s actual p child ∧ packetLength p child = 63 ∧
    Completed (Callee.sendPacket.target binary base) child serial trace ∧
    resumed = applyHistory ((List.range trace.length).map peers.queue).reverse serial ∧
    ScheduledQueue layout p.ordinary (Callee.sendPacket.target binary base) child
      ((List.range trace.length).map peers.queue) trace resumed ∧
    resumed.regs.get? .PC = some (Callee.sendPacket.resume base) ∧
    ObservedPath layout p.ordinary s resumed peers.leave epilogue final restores

def TailFacts (binary : Binary) (base : Addr) (s : CPU) (actual : Nat) (p : Placement)
    (trace : Transcript) (restores : List (List Access)) : Prop :=
  ∃ child serial, ∃ start : CPU,
    Entry p actual child (Callee.sendPacket.target binary base) ∧
    Completed (Callee.sendPacket.target binary base) child serial trace ∧
    QueuePointers s child ∧ QueueStateAtCall s actual p child ∧
    link child = Callee.sendPacket.resume base ∧ packetLength p child = 63 ∧
    start.pc = Callee.sendPacket.resume base ∧ start.reg 2#5 = s.reg 2#5 - 112#64 ∧
    restores = Fragment.leave.events start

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
      TailPath binary base layout p s actual peers m jump trace epilogue restores final ∧
      TailFacts binary base s actual p trace restores ∧
      trace.length ≤ 18000 ∧ VirtualState layout final returned ∧
      SystemRegistersAgree entered final ∧ RAMFrame p.ordinary entered final ∧
      returned.pc = s.reg 1 ∧ returned.reg 2 = s.reg 2 ∧
      (∀ u ∈ saveLocations, u.1 ≠ 0 → returned.reg u.1 = s.reg u.1) ∧
      (∀ r : Reg, r = 3 ∨ r = 4 → returned.reg r = current.reg r) ∧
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
  have ret : link child = Callee.sendPacket.resume base := by
    simp [link, linked_register .sendPacket childView]
  have spAfter := (afterSend_stack (current := next) childView
    (RISCV64.discv5_send_packet.equal.abi _ _ _ _ _ _ entry done).2.1 rfl).trans spills.sp
  have keep := RISCV64.discv5_send_packet.equal.effects _ _ _ _ _ _ entry done
  have fixed (r : Reg) (h : r = 3 ∨ r = 4) :
      (Fragment.leave.run (afterSend layout out next)).reg r = current.reg r := by
    rw [Fragment.fixed _ _ _ h]
    have same : readGpr out r = readGpr child r := by
      rcases h with rfl | rfl <;> unfold readGpr <;>
        simp (config := {decide := true}) only [if_false] <;> rw [keep.registers _ (by decide)]
    unfold afterSend
    rw [projected_reg, same, childView.regs.gprs]
    exact Callee.sendPacket.non_link_reg binary base current r (by rcases h with rfl | rfl <;> decide)
  refine ⟨final, _, jump, trace, epilogue, _, ⟨child, _, out, jal, entry.pc, ret, entry, ptr, q, len, done, rfl, queue, ?_, restore⟩,
    ⟨child, out, afterSend layout out next, entry, done, ptr, q, ret, len, afterSend_pc resume, spAfter, rfl⟩,
    bound, returnedView, stable, metadata, pc, sp, saved, fixed, queue_result entry inputs q published⟩
  rw [applyHistory_regs]; exact resume

end Discv5.SendWhoareyou.RISCV64
