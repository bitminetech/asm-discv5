import Proofs.Discv5NodeAddRISCV64PrologueSafety
import Proofs.Discv5NodeAddRISCV64Restore

namespace Discv5.NodeAdd.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement Access observe)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

theorem restore_safe {p : Placement} {s start : Machine} {base : Address}
    {enr : EthLib.Networking.Enr.Enr} (entry : Entry p s base enr) (frame : Frame p s start)
    (atStart : start.regs.get? .PC = some (restorePC base 0)) (sp : start.regs.get? .x2 = some (localStack s).base)
    (words : SavedImage p s start) (n : Nat) (fit : n ≤ 13) :
    SafeReplay p s base start (epilogueTrace s start base n fit) (restored s start base n) ∧
    PeerReplay p s base start (epilogueTrace s start base n fit) (restored s start base n) := by
  have stackReg (j : Nat) :
      (restored s start base j).regs.get? .x2 = some (localStack s).base :=
    (restored_keep s start base j .x2 (.inl rfl)).trans sp
  have safe (j : Nat) : SafeAt p s (restored s start base j) :=
    ⟨stack_at_depth entry (n := 144) (by decide) (stackReg j),restored_frame frame j⟩
  induction n with
  | zero => exact ⟨.done (safe 0),.done _⟩
  | succ n ih =>
    let i := restoreIndex n (by omega)
    let t := restored s start base n
    obtain ⟨off,_,op⟩ := restore_opcode n (by omega) i rfl
    have address : effectiveAddress t (siteAt i) = savedSlot s n := by
      unfold effectiveAddress
      rw [op]
      change (t.regs.get? .x2).getD 0 + (BitVec.ofNat 12 (8*n)).signExtend 64 = savedSlot s n
      rw [stackReg n,spill_immediate_value n (by omega)]
      rfl
    have pc : t.regs.get? .PC = some (sitePC base i) := by
      unfold sitePC
      rw [off]
      exact restored_pc atStart n
    have granted : EventGranted p s base (observed t (sitePC base i) (siteAt i)) := by
      apply granted_caller entry i
      · intro a w seen
        unfold observed observe at seen
        rw [op] at seen
        change some (effectiveAddress t (siteAt i),8) = some (a,w) at seen
        rw [address] at seen
        cases seen
        intro j hj
        exact ⟨stack s,by simp [readRegions],(spill_slot entry n (by omega)).1 j hj⟩
      · intro a w unavailable
        unfold observed observe at unavailable
        rw [op] at unavailable
        contradiction
    have aligned : WordEventAligned (observed t (sitePC base i) (siteAt i)) := by
      constructor
      · intro a seen
        unfold observed observe at seen
        rw [op] at seen
        change some (effectiveAddress t (siteAt i),8) = some (a,8) at seen
        rw [address] at seen
        have target : savedSlot s n = a := congrArg Prod.fst (Option.some.inj seen)
        rw [← target]
        exact (spill_slot entry n (by omega)).2
      · intro a unavailable
        unfold observed observe at unavailable
        rw [op] at unavailable
        contradiction
    have step := restore_one entry frame atStart sp words n (by omega)
    obtain ⟨prior,peers⟩ := ih (by omega)
    exact ⟨prior.append (.next (safe n) granted (caller_running entry i pc) step (.done (safe (n+1)))),
      peers.append (.next step (root_peer_step entry (safe n).2 i pc granted aligned step) (.done _))⟩

end Discv5.NodeAdd.RISCV64
