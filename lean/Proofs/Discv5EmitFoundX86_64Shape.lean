import Proofs.Discv5EmitFoundX86_64Deterministic

namespace Discv5.EmitFound.X86_64

open X86 Discv5.Baseline

set_option maxRecDepth 6500
set_option maxHeartbeats 1000000

structure Shape (g : Grants) (s : Cpu) (trace : Transcript) : Prop where
  prologue : trace.before = enterTrace s
  epilogue : trace.after = returnTrace s
  child : ∃ after, Discv5.Action.X86_64.Completed (actionEntryState s) after trace.action
  branch : if Fits s then
    ∃ v w z, trace.identifier = identifierTrace s v ∧ trace.recordSetup = recordSetupTrace s w ∧
      v.regs.rax = (actionBytes s).base ∧ v.regs.r15 = s.regs.rdi ∧
      w.regs.r12 = (actionBytes s).base ∧ w.regs.rbx = byteList s ∧
      w.mem.readSize .q (offsetField s) = cachedOffset s ∧
      w.regs.rbp = s.mem.readSize .q (lengthField s) ∧
      Discv5.Copy.X86_64.Entry (copyGrants g) (idEntryState s v) ∧
      Discv5.Copy.X86_64.Completed (idEntryState s v) w trace.idCopy ∧
      Discv5.Copy.X86_64.Entry (copyGrants g) (recordEntryState s w) ∧
      Discv5.Copy.X86_64.Completed (recordEntryState s w) z trace.copy
    else trace.identifier = [plain s 14, plain s 15] ∧ trace.idCopy = [] ∧ trace.recordSetup = [] ∧ trace.copy = []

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
  | emitted start atAction _ acted nz body atCopy _ copied second atCopy2 _ copied2 ending returnedPC =>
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
    have list := regs .rbx (by simp)
    have len := regs .rbp (by simp)
    have scratch := regs .r15 (by simp)
    have ready := outer_frame entry boundary
    have wrote := id_payload_frame entry fits ready out
    have expected := prepare_identifier entry ready wrote live (pc.trans (action_continuation s)) (sp.trans (action_return_stack s)) nz
    obtain ⟨eq, events⟩ := replay_to entry body expected atCopy rfl (.inr (copy_outside entry))
    cases eq
    have idFrame := id_frame entry wrote
    have validId := id_entry entry fits out scratch live (effect.1.trans entry.forward) idFrame
    have idDone := checked_copy_run copy validId copied
    have after := after_identifier entry fits out idFrame idDone
    have output := after.output.trans out
    have base := after.byteList.trans list
    have lengthReg := after.length.trans len
    have expected2 := prepare_record entry after.frame idDone.live after.pc after.rsp
    obtain ⟨eq, events2⟩ := replay_to entry second expected2 atCopy2 rfl (.inr (copy_outside entry))
    cases eq
    have recordFrame := record_frame entry after.frame
    have validRecord := record_entry entry fits output base after.offset lengthReg idDone.live (after.direction.trans (effect.1.trans entry.forward)) recordFrame
    have recordDone := checked_copy_run copy validRecord copied2
    have restored := record_saved entry fits output lengthReg (id_saved entry fits out (action_saved entry boundary) idDone) recordDone
    have outer := after_record_frame entry fits output lengthReg after.frame recordDone
    have retSP := recordDone.stack.trans (action_return_stack s)
    have cursor : ReturnReady s _ := ⟨recordDone.returned.trans (record_continuation s _), recordDone.live, retSP, outer, restored⟩
    obtain ⟨_, post⟩ := replay_to entry ending (return_path entry cursor) returnedPC rfl (.inl rfl)
    refine ⟨pre, post, ⟨_, acted⟩, ?_⟩
    rw [if_pos fits]
    exact ⟨_, _, _, events, events2, out, scratch, output, base, after.offset, lengthReg, validId, copied, validRecord, copied2⟩

end Discv5.EmitFound.X86_64
