import Proofs.Discv5EmitFoundRISCV64ActionBranch
import Proofs.Discv5EmitFoundRISCV64Return
import Models.Discv5EmitFoundRISCV64Replay

namespace Discv5.EmitFound.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

set_option maxRecDepth 6000

theorem reject_return {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (returnedAction : ActionReturned p s t base)
    (short : ¬ Fits p s) :
    let u := afterBranch base t 37
    BodyReplay base (link s) t [event base 23] u ∧
      BodyReplay base (link s) u (returnTrace s base) (returned s u base) ∧
      Frame p s (returned s u base) := by
  have result := action_invocation_result entry returnedAction
  rw [if_neg short] at result
  have branch := output_branch entry (action_frame entry returnedAction) returnedAction.pc result.1
  dsimp only at branch
  have ready : ReturnReady p s (afterBranch base t 37) base := by
    refine ⟨read_put _ _ _, ?_, branch.2, ?_⟩
    · unfold afterBranch
      rw [read_put_other _ _ _ _ (by decide), read_put_other _ _ _ _ (by decide)]
      exact returnedAction.sp
    · change stackCells p s t
      exact action_stack_cells entry returnedAction
  exact ⟨branch.1, (return_path entry ready).1, (return_path entry ready).2⟩

theorem reject_result {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (returnedAction : ActionReturned p s t base)
    (short : ¬ Fits p s) :
    ∀ phys, ¬ privatePhysical p s phys →
      (returned s (afterBranch base t 37) base).mem[phys.toNat]? = s.mem[phys.toNat]? := by
  intro phys outside
  have result := action_invocation_result entry returnedAction
  rw [if_neg short] at result
  rw [returned_mem]
  change t.mem[phys.toNat]? = _
  rw [result.2 phys (fun ⟨a, own, eq⟩ => outside ⟨a, .inr own, eq⟩)]
  exact action_memory entry (fun a own eq => outside ⟨a, .inl own, eq⟩)

theorem run_reject {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (action : CheckedAction) (entry : Entry p actual s base) (short : ¬ Fits p s) :
    ∃ t trace, Completed base s t trace ∧ trace.length ≤ 5000 ∧
      (∀ phys, ¬ privatePhysical p s phys → t.mem[phys.toNat]? = s.mem[phys.toNat]?) ∧
      Frame p s t ∧ t.regs.get? .PC = some (link s) ∧ t.regs.get? .x2 = s.regs.get? .x2 ∧
        ∀ i < 13, savedGpr t i = savedGpr s i := by
  obtain ⟨a, actionTrace, done, actionBound, actionReturned⟩ := action_run action entry
  let u := afterBranch base a 37
  let t := returned s u base
  let trace : Transcript := ⟨enterActionTrace s base, actionTrace, [event base 23], [], [], [], returnTrace s base⟩
  have actionResult := action_invocation_result entry actionReturned
  rw [if_neg short] at actionResult
  have path := reject_return entry actionReturned short
  refine ⟨t, trace, ?_, ?_, reject_result entry actionReturned short, path.2.2, returned_abi entry⟩
  · apply Completed.dropped (prepare_action entry).1 (prepare_action entry).2.pc
      (action_link (prepare_action entry).2) done actionResult.1 path.1 rfl ?_ path.2.1
    · exact read_put _ _ _
    · exact read_put _ _ _
  · simp [trace, Transcript.length, Transcript.body, Transcript.copy, enterActionTrace, prepareTrace,
      spillsTrace, returnTrace, restoreTrace] at *
    omega

theorem run_reject_reference {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (action : CheckedAction) (entry : Entry p actual s base) (short : ¬ Fits p s) :
    ∃ t trace, Completed base s t trace ∧
      ∀ record, Cache p s record → Result p s t record := by
  obtain ⟨t, trace, done, _, unchanged, _⟩ := run_reject action entry short
  refine ⟨t, trace, done, ?_⟩
  intro record cached
  obtain ⟨bytes, encoded, lengthEq, _⟩ := cached.encoded
  unfold Result expected
  rw [reference_encoded _ _ _ encoded, lengthEq, Action.reference_short (Nat.lt_of_not_ge short)]
  exact unchanged

end Discv5.EmitFound.RISCV64
