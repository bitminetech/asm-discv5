import Proofs.Discv5EmitRecordX86_64Deterministic

namespace Discv5.EmitRecord.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

structure Shape (g : Grants) (s : Cpu) (trace : Transcript) : Prop where
  prologue : trace.before = enterTrace s
  epilogue : trace.after = returnTrace s
  child : ∃ after, Discv5.Action.X86_64.Completed (actionEntryState s) after trace.action
  branch : if Fits s then
    ∃ middle after, trace.payload = payloadTrace s middle ∧ middle.regs.rax = (actionBytes s).base ∧
      middle.regs.rbx = stateAddress s ∧
      middle.regs.rbp = s.mem.readSize .q (lengthField s) ∧
      Discv5.Copy.X86_64.Entry (copyGrants g) (copyEntryState s middle) ∧
      Discv5.Copy.X86_64.Completed (copyEntryState s middle) after trace.copy
    else trace.payload = [plain s 14, plain s 15] ∧ trace.copy = []

theorem shape {g : Grants} {actual : Nat} {s t : Cpu} {trace : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry g actual s) (finished : Completed s t trace) :
    Shape g s trace := by
  cases finished with
  | @dropped a b c _ before branch after act start atAction _ acted zero body len _ ending returnedPC =>
    obtain ⟨rfl, pre⟩ := replay_to_action entry start atAction
    let u := actionEntryState s
    have valid := action_entry entry
    obtain ⟨pc, live, sp, _⟩ := action.abi g actual u _ _ valid acted
    obtain ⟨boundary, result⟩ := checked_result entry (action.reference g actual u _ _ valid acted)
    have rejected : ¬Fits s := by
      intro fits
      rw [if_pos fits] at result
      exact nonzero_output entry fits (result.1.symm.trans zero)
    have ready := outer_frame entry boundary
    have expected := reject_branch entry ready live (pc.trans (action_continuation s)) zero
    obtain ⟨eq, events⟩ := replay_same_length body expected len
    rw [eq] at ending
    have cursor : ReturnReady s (rejectState s b) :=
      ⟨rfl, live, sp.trans (action_return_stack s), ready, action_saved entry boundary⟩
    obtain ⟨_, post⟩ := replay_to entry ending (return_path entry cursor) returnedPC rfl (.inl rfl)
    exact ⟨pre, post, ⟨_, acted⟩, by simp [rejected, events]⟩
  | emitted start atAction _ acted nz body atCopy _ copied ending returnedPC =>
    obtain ⟨rfl, pre⟩ := replay_to_action entry start atAction
    let u := actionEntryState s
    have valid := action_entry entry
    obtain ⟨pc, live, sp, regs⟩ := action.abi g actual u _ _ valid acted
    have effect := action.effects g actual u _ _ valid acted
    obtain ⟨boundary, result⟩ := checked_result entry (action.reference g actual u _ _ valid acted)
    have fits : Fits s := by
      by_cases yes : Fits s
      · exact yes
      · rw [if_neg yes] at result
        exact False.elim (nz result.1)
    rw [if_pos fits] at result
    have out := result.1
    have src := regs .rbx (by simp)
    have len := regs .rbp (by simp)
    have ready := outer_frame entry boundary
    have wrote := payload_frame entry fits ready out
    have expected := payload entry ready wrote live (pc.trans (action_continuation s)) (sp.trans (action_return_stack s)) nz
    obtain ⟨eq, events⟩ := replay_to entry body expected atCopy rfl (.inr (copy_outside entry))
    cases eq
    have bound := copy_frame entry wrote
    have validCopy := copy_entry entry fits out src len live (effect.1.trans entry.forward) bound
    have kept := copy.abi (copyGrants g) _ _ _ validCopy copied
    have memory := (copy.memorySafety (copyGrants g) _ _ _ validCopy copied).2
    have liveEnd := ((copy.termination (copyGrants g) _ validCopy).2.1 _ _ copied).1
    have cursor : ReturnReady s _ := ⟨kept.2.2.trans (copy_continuation s _), liveEnd,
      kept.2.1.trans (copy_return_stack s _), copy_outer_frame entry fits out len bound memory,
      copy_saved entry fits out len (action_saved entry boundary) memory⟩
    obtain ⟨_, post⟩ := replay_to entry ending (return_path entry cursor) returnedPC rfl (.inl rfl)
    refine ⟨pre, post, ⟨_, acted⟩, ?_⟩
    rw [if_pos fits]
    exact ⟨_, _, events, out, src, len, validCopy, copied⟩

end Discv5.EmitRecord.X86_64
