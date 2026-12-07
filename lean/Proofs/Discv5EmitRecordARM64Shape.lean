import Proofs.Discv5EmitRecordARM64Safety

namespace Discv5.EmitRecord.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access)

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

structure Shape (s : State) (trace : Transcript) : Prop where
  prologue : trace.before = enterTrace s
  epilogue : trace.after = finishTrace s
  child : ∃ after, Discv5.Action.ARM64.Completed (actionEntryState s) after trace.action
  branch : if Fits s then
    ∃ middle after, trace.payload = payloadTrace s middle ∧ middle.readReg64 .x0 = (actionBytes s).base ∧
      middle.readReg64 (.gpr 19) = stateAddress s ∧
      middle.readReg64 (.gpr 20) = s.mem.read64 (lengthField s) ∧ middle.sp = (stack s).base ∧
      Boundary s (lengthStore middle).mem ∧ Discv5.Copy.ARM64.Entry (copyEntryState s middle) ∧
      Discv5.Copy.ARM64.Completed (copyEntryState s middle) after trace.copy
    else trace.payload = [plain s 14] ∧ trace.copy = []

private theorem rejected_cursor {actual : Nat} {s v : State} (entry : Entry actual s)
    (boundary : Boundary s v.mem) (live : v.status = .Running) (sp : v.sp = (stack s).base) :
    AfterCursor s 20 (rejectState s v) :=
  ⟨rfl, live, boundary.saved entry, sp⟩

theorem complete_shape {actual : Nat} {s t : State} {trace : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry actual s) (finished : Completed s t trace) :
    Shape s trace := by
  cases finished with
  | dropped start atAction _ acted zero body single _ ending returned =>
    obtain ⟨rfl, pre⟩ := replay_to_action entry start atAction
    let u := actionEntryState s
    have valid := action_caller entry
    obtain ⟨pc, live, sp, _⟩ := action.abi actual u _ _ valid acted
    have result := action.reference actual u _ _ valid acted
    have p := (action.memorySafety actual u _ _ valid acted).2.2
    have origin : ∀ a, (actionEntryState s).mem.perm a = s.mem.perm a := by
      intro a
      rw [action_memory]
      exact Discv5.Copy.ARM64.writeBytes_perm _ _ _ _
    have perms := fun (a : Address) => (p a).trans (origin a)
    obtain ⟨boundary, projected⟩ := action_result entry result perms
    have rejected : ¬Fits s := by
      intro fits
      rw [if_pos fits] at projected
      exact output_positive entry fits (projected.1.symm.trans zero)
    have expected := reject_branch entry (boundary.callerImage entry) live pc zero
    obtain ⟨state, events⟩ := replay_single_unique body expected single rfl
    rw [state] at ending
    have cursor := rejected_cursor entry boundary live sp
    obtain ⟨v, returnRun, last, _⟩ := finish entry cursor
    obtain ⟨_, post⟩ := replay_to entry ending returnRun returned last (.inl rfl)
    exact ⟨pre, post, ⟨_, acted⟩, by simp [rejected, events]⟩
  | emitted start atAction _ acted nz body atCopy _ copied ending returned =>
    obtain ⟨same, payloadEq, validCopy, fits, out, boundary⟩ := same_copy_entry action entry start atAction acted nz body atCopy
    cases same
    obtain ⟨rfl, pre⟩ := replay_to_action entry start atAction
    have valid := action_caller entry
    obtain ⟨_, _, sp, regs⟩ := action.abi actual (actionEntryState s) _ _ valid acted
    have source := regs 19 (by decide) (by decide) (by decide) (by decide)
    have count := regs 20 (by decide) (by decide) (by decide) (by decide)
    obtain ⟨stop, keep⟩ := copy.abi _ _ _ validCopy copied
    have perms := (copy.memorySafety _ _ _ validCopy copied).2.2
    have frame := (copy.memorySafety _ _ _ validCopy copied).2.1
    have copyBoundary := Boundary.mk (fun a => (perms a).trans (boundary.perms a)) (by
      intro a noStack noLoan
      rw [frame a ?_]
      · exact boundary.cells a noStack noLoan
      · intro hit
        rw [payload_dest out] at hit
        obtain ⟨i, hi, rfl⟩ := hit
        apply noLoan
        apply action_inside_loan entry fits
        rw [BitVec.add_assoc, show 24#64 = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add]
        exact Discv5.Bucket.ARM64.offset_in (action_extent_valid entry fits) (by
          have range : i < cachedLength s := by
            change i < (State.readReg64 _ (.gpr 20)).toNat at hi
            simpa only [count, cachedLength] using hi
          change 24 + i < length (cachedLength s)
          have covered := (record_length_bounds (cachedLength s)).1
          omega))
    have stack := (congrArg State.sp keep).trans sp
    have cursor : AfterCursor s 20 _ := ⟨stop, copied.2.2, copyBoundary.saved entry, stack⟩
    obtain ⟨v, returnRun, last, _⟩ := finish entry cursor
    obtain ⟨_, post⟩ := replay_to entry ending returnRun returned last (.inl rfl)
    refine ⟨pre, post, ⟨_, acted⟩, ?_⟩
    rw [if_pos fits]
    exact ⟨_, _, payloadEq, out, source, count, sp, boundary, validCopy, copied⟩

end Discv5.EmitRecord.ARM64
