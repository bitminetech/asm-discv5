import ImportedProofs.Discv5SendWhoareyouRISCV64.SendGeometry

namespace Discv5.SendWhoareyou.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.SendPacket.RISCV64
open Discv5.Action.RISCV64 (bufferLoan capacity used available)
open Discv5.RISCV64.LinuxRAM

set_option maxRecDepth 16000
set_option maxHeartbeats 850000

open Discv5.Baseline (Region)
open Discv5.Action.RISCV64 (buffer argScratch)
open Discv5.Bucket.RISCV64 (stackPointer savedGpr)
open Discv5.LogDistance.RISCV64 (link)

structure QueueSpace (binary : Binary) (base : Addr) (s : CPU) (layout : TranslatedMemory)
    (p : Placement) (actual : Nat) : Prop where
  header : QueueHeader s actual
  image : QueueImage (Callee.sendPacket.target binary base) s
  ctx : (scratch s).Valid
  record : (challengeSlot s).Valid
  ctxAlign : (s.reg 10#5).toNat % 8 = 0
  lower : 1600 ≤ (s.reg 2#5).toNat
  align : (s.reg 2#5).toNat % 16 = 0
  stackCtx : (privateStack s).Disjoint (scratch s)
  stackRecord : (privateStack s).Disjoint (challengeSlot s)
  stackQueue : (privateStack s).Disjoint (queueRegion s actual)
  queueCtx : (queueRegion s actual).Disjoint (scratch s)
  queueRecord : (queueRegion s actual).Disjoint (challengeSlot s)
  code : ∀ a, TextLoan (Callee.sendPacket.target binary base) a →
    ¬(privateStack s).Contains a ∧ ¬(queueRegion s actual).Contains a
  linkClear : ¬TextLoan (Callee.sendPacket.target binary base) (Callee.sendPacket.resume base)
  linkStack : ¬(privateStack s).Contains (Callee.sendPacket.resume base)
  linkQueue : ¬(queueRegion s actual).Contains (Callee.sendPacket.resume base)
  linkExec : p.executable (Callee.sendPacket.resume base)
  mapping : ∀ a, p.physical a = layout.backing a
  seeStack : ∀ a, (privateStack s).Contains a → layout.observed a
  seeQueue : ∀ a, (queueRegion s actual).Contains a → layout.observed a
  seeCtx : ∀ a, (scratch s).Contains a → layout.observed a
  seeRecord : ∀ a, (challengeSlot s).Contains a → layout.observed a
  seeCode : ∀ a, TextLoan (Callee.sendPacket.target binary base) a → layout.observed a

variable {binary : Binary} {base : Addr} {s current : CPU} {p : Placement} {actual : Nat}
    {layout : TranslatedMemory} {child entered : RegisterMachine} {challenge : Challenge}

theorem QueueSpace.seeFootprint (space : QueueSpace binary base s layout p actual)
    (a : Addr) (hit : QueueFootprint s actual a) : layout.observed a := by
  rcases hit with slot | data
  · exact space.seeCtx a ((slice_within space.ctx (offset := 16) (bytes := 8)
      (by change _ ≤ 65536; decide) (by decide)).2 a slot)
  · exact space.seeQueue a data

theorem QueueSpace.loan (space : QueueSpace binary base s layout p actual)
    (ptr : QueuePointers s child) (q : QueueStateAtCall s actual p child)
    (len : packetLength p child = 63) :
    QueuePeerLoan p child (Callee.sendPacket.target binary base) layout p.ordinary := by
  apply queue_loan space.mapping
  intro a hit
  rcases hit with code | read | stack | buffer
  · exact space.seeCode a code
  · exact (ptr.read_inside space.ctx space.record len read).elim (space.seeCtx a) (space.seeRecord a)
  · exact space.seeStack a (ptr.stack_inside space.lower stack).1
  · exact space.seeQueue a (q.region ▸ buffer)

def QueuePlatform (binary : Binary) (base : Addr) (s : CPU) (p : Placement)
    (actual : Nat) (entered : RegisterMachine) : Prop :=
  ∀ child, SystemRegistersAgree entered child → RAMFrame p.ordinary entered child →
    QueuePointers s child → buffer p child = queuePointer s →
    capacity p child = actual → packetLength p child = 63 →
    Boundary p child (Callee.sendPacket.target binary base)

theorem linked_register (call : Callee)
    (state : VirtualState layout child (call.enter binary base current)) :
    child.regs.get? .x1 = some (call.resume base) := by
  have linkReg := state.regs.gprs 1
  change (child.regs.get? .x1).map id = some ((current.put 1#5 (call.resume base)).reg 1#5) at linkReg
  simpa only [Option.map_id, id_eq, reg_put, if_neg (show (1#5) ≠ 0 from by decide), if_pos rfl] using linkReg

theorem send_entry (space : QueueSpace binary base s layout p actual)
    (aligned : base.toNat % 4 = 0)
    (platform : QueuePlatform binary base s p actual entered)
    (state : VirtualState layout child (Callee.sendPacket.enter binary base current))
    (system : SystemRegistersAgree entered child) (frame : RAMFrame p.ordinary entered child)
    (ready : PacketReady current (s.reg 10#5) (s.reg 11#5) challenge)
    (inputs : Inputs p child challenge.destination challenge.padding challenge.wireBytes)
    (sp : current.reg 2#5 = s.reg 2#5 - 112#64)
    (q : QueueStateAtCall s actual p child)
    (code : ∀ a, TextLoan (Callee.sendPacket.target binary base) a → current.mem.read8 a = s.mem.read8 a) :
    Entry p actual child (Callee.sendPacket.target binary base) := by
  have len := inputs.packetLength.symm.trans (wire_size challenge)
  obtain ⟨ptr, spReg, ctxReg, dstReg⟩ := queue_pointers (s := s) state ready.after_link
    ((Callee.sendPacket.non_link_reg binary base current 2#5 (by decide)).trans sp)
  have sameMem (call : Callee) : (call.enter binary base current).mem = current.mem := rfl
  have mem := sameMem .sendPacket
  obtain ⟨caller, action, zero, copy⟩ := space.image.native state space.mapping space.seeCode
    (fun a hit => by rw [mem]; exact code a hit)
  have linkReg := linked_register .sendPacket state
  have resume : link child = Callee.sendPacket.resume base := by simp [link, linkReg]
  have extent : (s.reg 10#5).toNat + 65536 ≤ 2^64 := space.ctx
  have low := space.lower
  have stackAlign := space.align
  have stackNat : (stackPointer child).toNat = (s.reg 2#5).toNat - 112 := by
    rw [ptr.sp, BitVec.toNat_sub, show (112#64).toNat = 112 from rfl]
    omega
  have raw : (bufferLoan p child) = queueRegion s actual := q.region
  refine ⟨platform _ system frame ptr q.pointer q.extent len, state.regs.pc, space.image.aligned,
    space.image.caller, caller, space.image.action, action, space.image.zero, zero, space.image.copy,
    copy, space.image.below, spReg, by omega, by omega, ?_, ?_, ctxReg, ?_, ?_, by omega, ?_, dstReg,
    ?_, ?_, ?_, q.extent, ?_, ?_, ?_, ?_, ?_, ?_, queue_saved state⟩
  · intro a hit
    have h := (ptr.stack_inside space.lower hit).1
    rw [raw]
    exact ⟨fun text => (space.code a text).1 h,
      fun read => (ptr.read_inside space.ctx space.record len read).elim
        (space.stackCtx a h) (space.stackRecord a h), space.stackQueue a h⟩
  · rw [raw]
    intro a hit
    exact ⟨fun text => (space.code a text).2 hit,
      fun read => (ptr.read_inside space.ctx space.record len read).elim
        (space.queueCtx a hit) (space.queueRecord a hit)⟩
  · rw [ptr.scratchPtr]; omega
  · rw [ptr.scratchPtr]; omega
  · rw [ptr.scratchPtr]; exact space.ctxAlign
  · rw [targetRegion, ptr.dst]
    exact (slice_within space.record (offset := 32) (bytes := 32)
      (by change _ ≤ 136; decide) (by decide)).1
  · rw [q.pointer]; exact space.header.valid
  · rw [q.pointer]; exact space.header.aligned
  · rw [q.count]; exact space.header.room
  · rw [q.count]; exact space.header.multiple
  · rw [resume]; exact linkReg
  · rw [resume, Callee.resume, BitVec.toNat_add, show (BitVec.ofNat 64 (Callee.sendPacket.site + 4)).toNat = 184 from rfl]
    omega
  · rw [resume]; exact space.linkExec
  · rw [resume]
    refine ⟨space.linkClear, ?_⟩
    rintro (stack | data)
    · exact space.linkStack (ptr.stack_inside space.lower stack).1
    · exact space.linkQueue (raw ▸ data)

end Discv5.SendWhoareyou.RISCV64
