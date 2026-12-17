import ImportedProofs.Discv5LookupAdvance.X86_64RequestPost
import Proofs.Discv5NodesRecordX86_64EmitPlatform

namespace Discv5.EmitDone.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress spillRegister spills writeN_outside read_word_unchanged)
open Discv5.Action.X86_64 (group_span)
open Discv5.Copy.X86_64 (readBytes)

open Discv5.PacketEncode.X86_64 (fixedRegs)
set_option maxRecDepth 32000
set_option maxHeartbeats 4600000

open Discv5.NodeAdd.X86_64 (platformState)

theorem lookup_action (s : Cpu) : platformState (actionEntryState s) = platformState s := by
  dsimp only [platformState,actionEntryState,beforeAction,copiedArgs,registerAt,
    Bucket.X86_64.withGap,Bucket.X86_64.afterPush,Flags.sub,Flags.fromResult]

theorem lookup_copy (s v : Cpu) : platformState (copyEntryState s v) = platformState v := by
  dsimp only [platformState,copyEntryState,copyArguments,registerAt,foundStore,foundInput,
    tested,Cpu.setRip,Flags.logic,Flags.fromResult]

theorem lookup_return (s z : Cpu) : platformState (returned s z) = platformState z := by
  dsimp only [platformState,returned,popState,gapRemoved,arithmeticAt,registerAt,Flags.add,Flags.fromResult]

theorem lookup_rejection (s v : Cpu) : platformState (rejectState s v) = platformState v := by
  dsimp only [platformState,rejectState,tested,Cpu.setRip,Flags.logic,Flags.fromResult]

theorem lookup_fixed {g : Grants} {actual : Nat} {s final : Cpu} {events : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (zero : Equal Zero.X86_64.requirements)
    (entry : Entry g actual s) (done : Completed s final events) : fixedRegs final = fixedRegs s := by
  apply PacketEncode.X86_64.platform_of_kept
  let u := actionEntryState s
  have valid := action_entry entry
  obtain ⟨v, acted, actionRun, actionLength, _⟩ := action.termination g actual u valid
  obtain ⟨actionEnd, live, sp, regs⟩ := action.abi g actual u v acted valid actionRun
  have effect := action.effects g actual u v acted valid actionRun
  have keep := NodesRecord.X86_64.action_platform action zero valid actionRun
  have result := action.reference g actual u v acted valid actionRun
  obtain ⟨boundary, branches⟩ := checked_result entry result
  have sp' := sp.trans (action_return_stack s)
  have at13 := actionEnd.trans (action_continuation s)
  have df : v.flags.df = false := effect.1.trans entry.forward
  have ready := outer_frame entry boundary
  have entered := prepare entry
  by_cases fits : Fits s
  · rw [if_pos fits] at branches
    obtain ⟨out, count, header, memory⟩ := branches
    have nz : v.regs.rax ≠ 0#64 := out.symm ▸ nonzero_output entry fits
    have src : v.regs.rbx = (input s).base := regs .rbx (by simp)
    have wrote := payload_frame entry fits ready out
    have passed := payload entry ready wrote live at13 sp' nz
    have m := copy_frame entry wrote
    let c := copyEntryState s v
    have validCopy := copy_entry entry fits out src live df m
    obtain ⟨w, bytes, copied, wLive, bytesLen⟩ := (copy.termination (copyGrants g) c validCopy).1
    have frame := (copy.memorySafety (copyGrants g) c w bytes validCopy copied).2
    obtain ⟨kept, spCopy, copiedEnd⟩ := copy.abi (copyGrants g) c w bytes validCopy copied
    have outReady : ReturnReady s w :=
      ⟨copiedEnd.trans (copy_continuation s v), wLive, spCopy.trans (copy_return_stack s v),
        copy_outer_frame entry fits out m frame, copy_saved entry fits out (action_saved entry boundary) frame⟩
    let t := returned s w
    let trace : Transcript := ⟨enterTrace s, acted, payloadTrace s v, bytes, returnTrace s⟩
    have completed : Completed s t trace :=
      Completed.emitted (a := u) (b := v) (c := c) (d := w) (t := t)
        (before := enterTrace s) (payload := payloadTrace s v) (after := returnTrace s)
        (action := acted) (copied := bytes) entered rfl (action_continuation s)
        actionRun nz passed rfl (copy_continuation s v) copied (return_path entry outReady) rfl
    rw [(completed_unique action entry done completed).1]
    have eq := congrArg platformState kept
    exact (lookup_return s w).trans (eq.trans ((lookup_copy s v).trans (keep.trans (lookup_action s))))
  · rw [if_neg fits] at branches
    have reject := reject_branch entry ready live at13 branches.1
    have outReady : ReturnReady s (rejectState s v) := ⟨rfl, live, sp', ready, action_saved entry boundary⟩
    let t := returned s (rejectState s v)
    let trace : Transcript := ⟨enterTrace s, acted, [plain s 13, plain s 14], [], returnTrace s⟩
    have completed : Completed s t trace :=
      Completed.dropped (a := u) (b := v) (c := rejectState s v) (t := t)
        (before := enterTrace s) (branch := [plain s 13, plain s 14]) (after := returnTrace s)
        (action := acted) entered rfl (action_continuation s) actionRun branches.1 reject rfl rfl
        (return_path entry outReady) rfl
    rw [(completed_unique action entry done completed).1]
    exact (lookup_return s _).trans ((lookup_rejection s v).trans (keep.trans (lookup_action s)))

end Discv5.EmitDone.X86_64
