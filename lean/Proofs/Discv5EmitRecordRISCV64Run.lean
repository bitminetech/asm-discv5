import Models.Discv5EmitRecordRISCV64Replay
import Proofs.Discv5EmitRecordRISCV64Record

namespace Discv5.EmitRecord.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement Access savedGpr)

set_option Elab.async false
set_option maxRecDepth 6500

theorem dropped_path {p : Placement} {s t : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (post : ActionReturned p s t base) (short : ¬Fits p s) :
    BodyReplay base (link s) t [event base 21] (afterBranch base t 27) ∧
      ReturnReady p s (afterBranch base t 27) base := by
  have result := action_invocation_result entry post
  rw [if_neg short] at result
  have zero : t.regs.get? .x10 = some 0#64 := result.1
  have branch := output_branch entry (action_frame entry post) post.pc zero
  dsimp only at branch
  rw [if_pos rfl] at branch
  refine ⟨branch.1, ⟨read_put _ _ _, ?_, branch.2, ?_⟩⟩
  · exact (read_put_other _ .PC .x2 _ (by decide)).trans ((read_put_other _ .nextPC .x2 _ (by decide)).trans post.sp)
  · intro a owns
    exact action_stack_cells entry post a owns

structure Execution (p : Placement) (s t : Machine) (base : Address) : Prop where
  frame : Frame p s t
  stack : t.regs.get? .x2 = s.regs.get? .x2
  registers : ∀ i < 13, savedGpr t i = savedGpr s i
  result : Result p s t

structure TraceShape (p : Placement) (s : Machine) (base : Address) (trace : Transcript) : Prop where
  start : trace.before = enterActionTrace p s base
  finish : trace.after = returnTrace s base
  action : ∃ t, Discv5.Action.RISCV64.Completed (actionPC base) (actionStart p s base) t trace.action
  tail : if Fits p s then
    trace.payload = payloadTrace p s base ∧ ∃ t u, CopyReady p s (copyStart p s t base) base ∧
      Discv5.Copy.RISCV64.Call (copyPC base) (copyStart p s t base) u trace.copy
    else trace.payload = [event base 21] ∧ trace.copy = []

private theorem return_execution {p : Placement} {s u : Machine} {actual : Nat} {base : Address}
    (entry : Entry p actual s base) (frame : Frame p s (returned s u base))
    (result : Result p s (returned s u base)) : Execution p s (returned s u base) base := by
  refine ⟨frame, ?_, fun i hi => returned_saved entry i hi, result⟩
  unfold returned released
  rw [read_put_other _ .PC .x2 _ (by decide), read_put_other _ .nextPC .x2 _ (by decide),
    read_put_other _ .PC .x2 _ (by decide), read_put, entry.stackReg]

private theorem spills_length (s : Machine) (base : Address) (n : Nat) (fit : n ≤ 13) :
    (spillsTrace s base n fit).length = 1 + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [spillsTrace, List.length_append, ih (by omega)]; rfl

private theorem enter_length (p : Placement) (s : Machine) (base : Address) :
    (enterActionTrace p s base).length = 21 := by
  rw [enterActionTrace, prepareTrace, List.length_append, List.length_append, spills_length]
  rfl

private theorem return_length (s : Machine) (base : Address) : (returnTrace s base).length = 15 := rfl

private theorem payload_length (p : Placement) (s : Machine) (base : Address) : (payloadTrace p s base).length = 6 := rfl

set_option maxHeartbeats 1200000 in
theorem run {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry p actual s base) :
    ∃ t trace, Completed base s t trace ∧ trace.length ≤ 3900 ∧ Execution p s t base ∧ TraceShape p s base trace := by
  obtain ⟨first, ready⟩ := prepare_action entry
  obtain ⟨v, actionTrace, called, actionLen, actionPost⟩ := action_run action entry
  by_cases fits : Fits p s
  · obtain ⟨middle, copyReady⟩ := prepare_copy entry actionPost fits
    obtain ⟨w, copyTrace, copied, copyLen, copyPost⟩ := copy_run copy entry actionPost fits
    have result := action_invocation_result entry actionPost
    rw [if_pos fits] at result
    have nonzero : v.regs.get? .x10 ≠ some 0#64 := fun eq => nonzero_action_output entry fits (Option.some.inj (result.1.symm.trans eq))
    have returns : ReturnReady p s w base := ⟨copyPost.pc, copyPost.sp, copyPost.frame, copyPost.stack⟩
    obtain ⟨finish, frame⟩ := return_path entry returns
    have live : (returned s w base).regs.get? .PC = some (link s) := read_put _ _ _
    have done := Completed.emitted first ready.pc (action_link ready) called nonzero middle copyReady.pc
      (copy_region_arguments copyReady).2.2 copied finish live
    refine ⟨_, _, done, ?_, return_execution entry frame (emitted_result entry fits actionPost copyPost),
      rfl, rfl, ⟨v, called⟩, ?_⟩
    · have limit := entry.lengthLimit
      change cachedLength p s ≤ 300 at limit
      simp only [Transcript.length, Transcript.body, List.length_append, enter_length, return_length, payload_length]
      omega
    · rw [if_pos fits]
      exact ⟨rfl, v, w, copyReady, copied⟩
  · obtain ⟨branch, returnReady⟩ := dropped_path entry actionPost fits
    obtain ⟨finish, frame⟩ := return_path entry returnReady
    have result := action_invocation_result entry actionPost
    rw [if_neg fits] at result
    have live : (returned s (afterBranch base v 27) base).regs.get? .PC = some (link s) := read_put _ _ _
    have done := Completed.dropped first ready.pc (action_link ready) called result.1 branch rfl returnReady.pc
      finish live
    refine ⟨_, _, done, ?_, return_execution entry frame (dropped_result entry actionPost fits),
      rfl, rfl, ⟨v, called⟩, ?_⟩
    · simp only [Transcript.length, Transcript.body, List.length_append, enter_length, return_length,
        List.length_cons, List.length_nil]
      omega
    · rw [if_neg fits]
      exact ⟨rfl, rfl⟩

end Discv5.EmitRecord.RISCV64
