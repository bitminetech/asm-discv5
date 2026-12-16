import Proofs.Discv5NodesRecordARM64Reads
import Proofs.Discv5EmitFoundARM64Deterministic
import Proofs.Discv5NodesRecordARM64EmitPlatform

namespace Discv5.NodesRecord.EmitARM64
open Arm64 Discv5.Baseline
open Discv5.EmitFound.ARM64
open Discv5.NodeFind.ARM64 (keptMachine)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

private theorem finish_platform {actual : Nat} {initial first : State} (entry : Entry actual initial)
    (cursor : AfterCursor initial 28 first) :
    ∃ t, Replay initial.pc (continuation initial) first (finishTrace initial) t ∧
      t.pc = continuation initial ∧ keptMachine t = keptMachine first ∧
      t.readReg64 (.gpr 18) = first.readReg64 (.gpr 18) ∧ t.mem = first.mem := by
  obtain ⟨prefixRun, restored⟩ := popBody entry cursor 5 (by decide)
  let mid := restoreBody initial first 5
  let prepared := returnReady initial mid
  let t := prepared.setPC (continuation initial)
  have c33 : AfterCursor initial 33 mid := restored
  have top := topPair entry c33
  have lr : prepared.readReg64 .lr = continuation initial := rfl
  have lastStep : (program initial.pc).evalInst instructions[34]! prepared = t := by
    change prepared.setPC (prepared.readReg64 .lr) = _
    rw [lr]
  have last := retire_body (current := prepared) entry 34 c33.saved.loaded cursor.live rfl lastStep
  exact ⟨t,prefixRun.append (top.append last),rfl,rfl,rfl,rfl⟩

theorem platform {actual : Nat} {s final : State} {events : Transcript}
    (action : CheckedAction) (copy : CheckedCopy) (zero : Equal Zero.ARM64.requirements)
    (entry : Entry actual s) (done : Completed s final events) :
    keptMachine final = keptMachine s ∧ final.readReg64 (.gpr 18) = s.readReg64 (.gpr 18) ∧
    ARM64.Reads s.mem final.mem := by
  obtain ⟨v, actionTrace, actionReplay, _, result, resumed, live, sp, listReg, lengthReg, scratchReg, perms⟩ :=
    invoke_action action entry
  obtain ⟨boundary, contract⟩ := action_result entry result perms
  have entered := prepare entry
  have keep := ARM64.action_platform action zero (action_caller entry) actionReplay
  have readAction : ARM64.Reads s.mem v.mem := by
    refine ARM64.Reads.trans ?_ (ARM64.Reads.action action zero (action_caller entry) actionReplay)
    rw [action_memory]
    exact ARM64.Reads.bytes _ _ _
  have fixed := (action.abi actual (actionEntryState s) v actionTrace (action_caller entry) actionReplay).2.2.2
    18 (by decide) (by decide) (by decide) (by decide)
  by_cases fits : Fits s
  · rw [if_pos fits] at contract
    obtain ⟨out, added, header, actionFrame⟩ := contract
    have minimum := (record_length_bounds (cachedLength s)).1
    have writable : v.mem.canWrite (v.readReg64 .x0 + 48#64) 8 = true := by
      rw [out]
      exact payload_writable entry boundary fits 48 8 (by omega)
    have nz : v.readReg64 .x0 ≠ 0#64 := out.symm ▸ output_positive entry fits
    have afterStore := copy_boundary entry boundary fits out
    have first := id_spec entry out scratchReg live sp
    have firstRun := payload entry (boundary.callerImage entry) (afterStore.callerImage entry) live resumed writable nz
    obtain ⟨w, idTrace, idDone⟩ := invoke_copy (c := idEntry s v) copy entry afterStore fits first
    obtain ⟨out₂, list₂, count₂⟩ := id_keeps idDone.kept out listReg lengthReg
    have sp₂ : w.sp = (stack s).base := (congrArg State.sp idDone.kept).trans sp
    have second := record_spec entry out₂ list₂ count₂ idDone.native.2.2 sp₂
    have secondRun := record_setup entry idDone.boundary idDone.native.2.2 idDone.resume list₂
    have between : Boundary s (copyEntryState s w).mem := idDone.boundary
    obtain ⟨x, copyTrace, recDone⟩ := invoke_copy copy entry between fits second
    have sp₃ : x.sp = (stack s).base := (congrArg State.sp recDone.kept).trans sp₂
    have cursor : AfterCursor s 28 x := ⟨recDone.resume, recDone.native.2.2, recDone.boundary.saved entry, sp₃⟩
    obtain ⟨t,terminal,ret,machine,x18,mem⟩ := finish_platform entry cursor
    let trace : Transcript := ⟨enterTrace s,actionTrace,payloadTrace s v,idTrace,recordTrace s,copyTrace,finishTrace s⟩
    have emitted : Completed s t trace :=
      .emitted entered rfl rfl actionReplay nz firstRun rfl rfl idDone.native
        secondRun rfl rfl recDone.native terminal ret
    rw [(completed_unique action copy entry done emitted).1]
    have k1 := congrArg keptMachine idDone.kept
    have k2 := congrArg keptMachine recDone.kept
    have r1 := congrArg (fun q => q.readReg64 (.gpr 18)) idDone.kept
    have r2 := congrArg (fun q => q.readReg64 (.gpr 18)) recDone.kept
    exact ⟨machine.trans (k2.trans (k1.trans keep)),x18.trans (r2.trans (r1.trans fixed)),by
      rw [mem]
      have firstRead := ARM64.Reads.copy (call_copy_entry (c := idEntry s v) entry afterStore fits first) idDone.native
      have secondRead := ARM64.Reads.copy (call_copy_entry entry between fits second) recDone.native
      have stored : ARM64.Reads v.mem (idEntry s v).mem :=
        ARM64.Reads.word v.mem (v.readReg64 .x0 + 48#64) (v.readReg64 (.gpr 20))
      exact ((readAction.trans stored).trans firstRead).trans secondRead⟩
  · rw [if_neg fits] at contract
    have branch := reject_branch entry (boundary.callerImage entry) live resumed contract.1
    have cursor : AfterCursor s 28 (rejectState s v) := ⟨rfl,live,boundary.saved entry,sp⟩
    obtain ⟨t,terminal,ret,machine,x18,mem⟩ := finish_platform entry cursor
    let trace : Transcript := ⟨enterTrace s,actionTrace,[plain s 15],[],[],[],finishTrace s⟩
    have dropped : Completed s t trace :=
      .dropped entered rfl rfl actionReplay contract.1 branch rfl rfl terminal ret
    rw [(completed_unique action copy entry done dropped).1]
    exact ⟨machine.trans keep,x18.trans fixed,by rw [mem]; exact readAction⟩

end Discv5.NodesRecord.EmitARM64
