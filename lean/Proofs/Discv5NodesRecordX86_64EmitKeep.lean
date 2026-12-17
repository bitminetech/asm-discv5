import Proofs.Discv5EmitFoundX86_64Deterministic
import Proofs.Discv5NodesRecordX86_64EmitPlatform
import Proofs.Discv5NodesRecordX86_64FindFrame

namespace Discv5.NodesRecord.EmitX86_64
open X86 Discv5.Baseline
open Discv5.EmitFound.X86_64
open Discv5.Bucket.X86_64 (spillAddress spill_one_less)
open Discv5.NodeAdd.X86_64 (platformState)
attribute [local irreducible] byteList
set_option maxRecDepth 18000
set_option maxHeartbeats 6200000

private theorem copy_platform {c t : Cpu} {events : List Copy.X86_64.Observation}
    (done : Copied c t events) : platformState t = platformState c := by
  have eq := congrArg platformState done.kept
  exact eq

private theorem at_action (s : Cpu) : platformState (actionEntryState s) = platformState s := by
  dsimp only [platformState,actionEntryState,beforeAction,alignedLength,adjusted,lengthLoaded,stateLoaded,
    scratchSaved,registerAt,Bucket.X86_64.withGap,Bucket.X86_64.afterPush,
    Flags.logic,Flags.sub,Flags.fromResult]

private theorem at_identifier (s v : Cpu) : platformState (idEntryState s v) = platformState v := by
  dsimp only [platformState,idEntryState,idArguments,registerAt,lengthStore,outputSaved,lengthInput,
    tested,Cpu.setRip,Flags.logic,Flags.fromResult]

private theorem at_record (s w : Cpu) : platformState (recordEntryState s w) = platformState w := by
  dsimp only [platformState,recordEntryState,recordArguments,registerAt,recordSource,recordOffset,
    recordDest,arithmeticAt,Flags.add,Flags.fromResult]

private theorem at_return (s z : Cpu) : platformState (returned s z) = platformState z := by
  dsimp only [platformState,returned,popState,gapRemoved,arithmeticAt,registerAt,Flags.add,Flags.fromResult]

private theorem at_rejection (s v : Cpu) : platformState (rejectState s v) = platformState v := by
  dsimp only [platformState,rejectState,tested,Cpu.setRip,Flags.logic,Flags.fromResult]

theorem platform {g : Grants} {actual : Nat} {s final : Cpu} {events : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (zero : Equal Zero.X86_64.requirements)
    (entry : Entry g actual s) (done : Completed s final events) :
    platformState final = platformState s := by
  let u := actionEntryState s
  have valid := action_entry entry
  obtain ⟨v, acted, actionRun, _, _⟩ := action.termination g actual u valid
  obtain ⟨actionEnd, live, sp, regs⟩ := action.abi g actual u v acted valid actionRun
  have effect := action.effects g actual u v acted valid actionRun
  have keep := X86_64.action_platform action zero valid actionRun
  obtain ⟨boundary, branches⟩ := checked_result entry (action.reference g actual u v acted valid actionRun)
  by_cases fits : Fits s
  · rw [if_pos fits] at branches
    obtain ⟨out, count, header, memory⟩ := branches
    have nz : v.regs.rax ≠ 0#64 := out.symm ▸ nonzero_output entry fits
    have list : v.regs.rbx = byteList s := regs .rbx (by simp)
    have len : v.regs.rbp = s.mem.readSize .q (lengthField s) := regs .rbp (by simp)
    have scratch : v.regs.r15 = s.regs.rdi := regs .r15 (by simp)
    have sp' := sp.trans (action_return_stack s)
    have at14 := actionEnd.trans (action_continuation s)
    have df : v.flags.df = false := effect.1.trans entry.forward
    have ready := outer_frame entry boundary
    have wrote := id_payload_frame entry fits ready out
    have passed := prepare_identifier entry ready wrote live at14 sp' nz
    have idFrame := id_frame entry wrote
    let c := idEntryState s v
    have validId := id_entry entry fits out scratch live df idFrame
    obtain ⟨w, idEvents, idDone⟩ := invoke_copy copy validId
    have after := after_identifier entry fits out idFrame idDone
    have output : w.regs.r12 = (actionBytes s).base := after.output.trans out
    have base : w.regs.rbx = byteList s := after.byteList.trans list
    have lengthReg : w.regs.rbp = s.mem.readSize .q (lengthField s) := after.length.trans len
    have direction : w.flags.df = false := after.direction.trans df
    have prepared := prepare_record entry after.frame idDone.live after.pc after.rsp
    have recordFrame := record_frame entry after.frame
    let d := recordEntryState s w
    have validRecord := record_entry entry fits output base after.offset lengthReg idDone.live direction recordFrame
    obtain ⟨z, bytes, recordDone⟩ := invoke_copy copy validRecord
    have restored : Saved s z.mem := record_saved entry fits output lengthReg
      (id_saved entry fits out (action_saved entry boundary) idDone) recordDone
    have outer := after_record_frame entry fits output lengthReg after.frame recordDone
    have retSP : z.regs.rsp = spillAddress s 7 := by
      rw [recordDone.stack]
      change spillAddress s 8 + 8#64 = spillAddress s 7
      rw [← spill_one_less s 7, BitVec.sub_add_cancel]
    have retPC : z.rip = copyResume s.rip := recordDone.returned.trans (record_continuation s w)
    have outReady : ReturnReady s z := ⟨retPC, recordDone.live, retSP, outer, restored⟩
    let t := returned s z
    let trace : Transcript := ⟨enterTrace s, acted, identifierTrace s v, idEvents, recordSetupTrace s w, bytes, returnTrace s⟩
    have completed : Completed s t trace :=
      Completed.emitted (a := u) (b := v) (c := c) (d := w) (e := d) (f := z) (t := t)
        (before := enterTrace s) (identifier := identifierTrace s v) (recordSetup := recordSetupTrace s w)
        (after := returnTrace s) (action := acted) (idEvents := idEvents) (copyEvents := bytes)
        (prepare entry) rfl (action_continuation s) actionRun nz passed rfl (id_continuation s v) idDone.completed
        prepared rfl (record_continuation s w) recordDone.completed (return_path entry outReady) rfl
    rw [(completed_unique action entry done completed).1]
    exact (at_return s z).trans ((copy_platform recordDone).trans ((at_record s w).trans
      ((copy_platform idDone).trans ((at_identifier s v).trans (keep.trans (at_action s))))))
  · have sp' := sp.trans (action_return_stack s)
    have at14 := actionEnd.trans (action_continuation s)
    have ready := outer_frame entry boundary
    have entered := prepare entry
    rw [if_neg fits] at branches
    have reject := reject_branch entry ready live at14 branches.1
    have outReady : ReturnReady s (rejectState s v) := ⟨rfl, live, sp', ready, action_saved entry boundary⟩
    let t := returned s (rejectState s v)
    let trace : Transcript := ⟨enterTrace s, acted, [plain s 14, plain s 15], [], [], [], returnTrace s⟩
    have completed : Completed s t trace :=
      Completed.dropped (a := u) (b := v) (c := rejectState s v) (t := t)
        (before := enterTrace s) (branch := [plain s 14, plain s 15]) (after := returnTrace s)
        (action := acted) entered rfl (action_continuation s) actionRun branches.1 reject rfl rfl
        (return_path entry outReady) rfl
    rw [(completed_unique action entry done completed).1]
    exact (at_return s _).trans ((at_rejection s v).trans (keep.trans (at_action s)))

end Discv5.NodesRecord.EmitX86_64
