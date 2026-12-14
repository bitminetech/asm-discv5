import ImportedProofs.Discv5ReseedRISCV64.WholeSchedule
import ImportedProofs.Discv5SendWhoareyouRISCV64.SendQueueComplete
import ImportedProofs.Discv5SendWhoareyouRISCV64.SendQueueRun
import ImportedProofs.Discv5SendWhoareyouRISCV64.SendReturn

namespace Discv5.SendWhoareyou.RISCV64
open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement)

set_option maxRecDepth 14000
set_option maxHeartbeats 2400000

theorem queue_system {p : Placement} {actual : Nat} {base : Addr}
    {m t : RegisterMachine} {trace : Discv5.SendPacket.RISCV64.Transcript}
    (entry : Discv5.SendPacket.RISCV64.Entry p actual m base)
    (done : Discv5.SendPacket.RISCV64.Completed base m t trace) :
    SystemRegistersAgree m t := by
  have kept := (Discv5.SendPacket.RISCV64.execution_facts RISCV64.discv5_action.equal
    RISCV64.discv5_copy.equal entry done).1.frame.stable.1
  intro r outside
  apply kept.registers
  cases r <;> first | rfl | exact False.elim (by revert outside; decide)

theorem projected_canRead (layout : TranslatedMemory) (out : RegisterMachine)
    (m : Arm64.Memory) (a : Addr) (n : Nat) :
    (projectedMemory layout out m).canRead a n = m.canRead a n := by
  have eager (q : Addr) : (projectedMemory layout out m).isLazyFree q = m.isLazyFree q := by
    classical
    by_cases h : layout.observed q
    · cases eq : m.cells q with
      | none => simp [Arm64.Memory.isLazyFree, projectedMemory, Arm64.Memory.rawPerm, h, eq]
      | some pair =>
        rcases pair with ⟨perm, val⟩
        cases perm <;> simp [Arm64.Memory.isLazyFree, projectedMemory, Arm64.Memory.rawPerm, h, eq]
    · simp [Arm64.Memory.isLazyFree, projectedMemory, h]
  have same (test : Option Arm64.Perm → Bool) :
      (projectedMemory layout out m).allPerm test a n = m.allPerm test a n := by
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allPerm, projected_permissions_rwx, ih]
  have ready : (projectedMemory layout out m).allNoLazyFree a n = m.allNoLazyFree a n := by
    clear same
    induction n generalizing a with
    | zero => rfl
    | succ n ih => simp only [Arm64.Memory.allNoLazyFree, eager, ih]
  simp only [Arm64.Memory.canRead, same, ready]

theorem leave_grants {s : CPU} (aligned : (s.reg 2).toNat % 16 = 0)
    (read : ∀ a ∈ saveLocations, s.mem.canRead (s.reg 2 + BitVec.ofNat 64 a.2) 8 = true) :
    ∀ e ∈ Fragment.leave.data s, e.permitted s.mem = true := by
  rw [leave_data]
  change ∀ e ∈ saveLocations.map (fun slot => Access.read (s.reg 2 + BitVec.ofNat 64 slot.2) .double),
    e.permitted s.mem = true
  intro e hit
  obtain ⟨slot, saved, rfl⟩ := List.mem_map.mp hit
  have legal : ∀ a ∈ saveLocations, a.2 < 2^64 ∧ a.2 % 8 = 0 := by decide +kernel
  obtain ⟨small, align⟩ := legal slot saved
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, read slot saved⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  omega

/-- Compose the checked native queue result with the actual register restores.
    The grants concern the original spill slots and linked text. The returned
    register file and its permission checks follow from the nested execution. -/
theorem queue_return {binary : Binary} {base : Addr} {layout : TranslatedMemory}
    {p : Placement} {actual : Nat} {challenge : Challenge}
    {child out entered : RegisterMachine} {original current : CPU}
    {trace : Discv5.SendPacket.RISCV64.Transcript}
    (platform : PeerPlatform layout p.ordinary entered original)
    (view : VirtualState layout child current)
    (system : SystemRegistersAgree entered child) (metadata : RAMFrame p.ordinary entered child)
    (entry : Discv5.SendPacket.RISCV64.Entry p actual child (Callee.sendPacket.target binary base))
    (done : Discv5.SendPacket.RISCV64.Completed (Callee.sendPacket.target binary base) child out trace)
    (resume : out.regs.get? .PC = some (Callee.sendPacket.resume base))
    (result : publication p child out challenge)
    (text : CallerText binary base original current)
    (rights : SamePermission original current)
    (stack : current.reg 2 = original.reg 2 - 112#64) (aligned : (current.reg 2).toNat % 16 = 0)
    (even : (original.reg 1).toNat % 2 = 0)
    (spills : ∀ u ∈ saveLocations, current.mem.read64 (current.reg 2 + BitVec.ofNat 64 u.2) = original.reg u.1)
    (read : ∀ u ∈ saveLocations, current.mem.canRead (current.reg 2 + BitVec.ofNat 64 u.2) 8 = true)
    (code : ∀ i < Crypto.Keccak256.byteLength binary.chunks,
      let phys := layout.backing (base + BitVec.ofNat 64 i)
      ¬Discv5.SendPacket.RISCV64.privatePhysical p child phys ∧
      (120 ≤ Discv5.Action.RISCV64.available p child →
      ¬Discv5.SendPacket.RISCV64.outputPhysical p child phys))
    (slots : ∀ u ∈ saveLocations, ∀ i < 8,
      let phys := layout.backing (current.reg 2 + BitVec.ofNat 64 u.2 + BitVec.ofNat 64 i)
      ¬Discv5.SendPacket.RISCV64.privatePhysical p child phys ∧
      (120 ≤ Discv5.Action.RISCV64.available p child →
      ¬Discv5.SendPacket.RISCV64.outputPhysical p child phys))
    (loan : QueuePeerLoan p child (Callee.sendPacket.target binary base) layout p.ordinary)
    (queuePeers : List (Option (PeerWrite layout p.ordinary)))
    (count : queuePeers.length = trace.length)
    (peers : List (Option (PeerWrite layout p.ordinary)))
    (ticks : peers.length = (Fragment.leave.events (afterSend layout out current)).length) :
    ScheduledQueue layout p.ordinary (Callee.sendPacket.target binary base) child queuePeers trace
      (applyHistory queuePeers.reverse out) ∧
    ∃ final asts, ObservedPath layout p.ordinary original (applyHistory queuePeers.reverse out) peers asts final
      (Fragment.leave.events (afterSend layout out current)) ∧
      VirtualState layout final (Fragment.leave.run (afterSend layout out current)) ∧
      SystemRegistersAgree entered final ∧ RAMFrame p.ordinary entered final ∧
      let returned := Fragment.leave.run (afterSend layout out current)
      returned.pc = original.reg 1 ∧ returned.reg 2 = original.reg 2 ∧
      (∀ u ∈ saveLocations, u.1 ≠ 0 → returned.reg u.1 = original.reg u.1) ∧
      returned.mem = (afterSend layout out current).mem := by
  have checked := RISCV64.discv5_send_packet.equal
  have sp := (checked.abi _ _ _ _ _ _ entry done).2.1
  have frame := (checked.memorySafety _ _ _ _ _ _ entry done).2.1
  have live := queue_completed_live entry done (present_of_view view.regs)
  have same : (afterSend layout out current).reg 2 = current.reg 2 :=
    afterSend_stack view sp rfl
  have saved := afterSend_spills view result same spills slots
  refine ⟨schedule_queue entry done (present_of_view view.regs) loan queuePeers count, ?_⟩
  refine afterSend_return platform (applyHistory_view queuePeers.reverse (afterSend_view resume live))
    resume ((system.trans (queue_system entry done)).trans (applyHistory_system queuePeers.reverse out))
    ((metadata.trans frame).trans (applyHistory_frame queuePeers.reverse out)) (afterSend_text view text result code) rights
    (same.trans stack) even saved (leave_grants ?_ ?_) peers ticks
  · rw [same]
    exact aligned
  · intro u hit
    rw [same]
    exact (projected_canRead layout out current.mem _ _).trans (read u hit)

end Discv5.SendWhoareyou.RISCV64
