import Proofs.Discv5EmitFoundARM64Record

namespace Discv5.EmitFound.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (write64_outside)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem run {actual : Nat} {s : State} (action : CheckedAction) (copy : CheckedCopy) (entry : Entry actual s) :
    ∃ t trace, Completed s t trace ∧ trace.length ≤ 3046 ∧
      (∀ enr, Cache s enr → Result s t enr) ∧
      t.pc = continuation s ∧ t.status = .Running ∧ t.sp = s.sp ∧ Nonvolatile s t ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab ∧
      (∀ a, ¬LocalWrite s a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a → t.mem.cells a = s.mem.cells a) := by
  obtain ⟨v, actionTrace, actionReplay, actionLength, result, resumed, live, sp, listReg, lengthReg, scratchReg, perms⟩ :=
    invoke_action action entry
  obtain ⟨boundary, contract⟩ := action_result entry result perms
  have entered := prepare entry
  have effects := action.effects actual (actionEntryState s) v actionTrace (action_caller entry) actionReplay
  have bound : cachedLength s ≤ 300 := entry.lengthLimit
  have exactLimit : length (cachedLength s) ≤ 360 := by unfold length dataOffset; omega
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
    obtain ⟨t, terminal, returned, unwind, running, mem, regs, control, symbols⟩ := finish entry cursor
    let trace : Transcript := ⟨enterTrace s, actionTrace, payloadTrace s v, idTrace, recordTrace s, copyTrace, finishTrace s⟩
    have intact (a : Address) (noStack : ¬LocalWrite s a)
        (noOutput : ¬(actionBytes s).Contains a) (noCount : ¬(usedWord s).Contains a) : t.mem.cells a = s.mem.cells a := by
      rw [mem, recDone.outside a (fun h => noOutput (inside_action entry fits minimum h))]
      change w.mem.cells a = _
      rw [idDone.outside a (fun h => noOutput (inside_action entry fits (offset := 16) (width := 32) (by omega) h))]
      change (v.mem.write64 (v.readReg64 .x0 + 48#64) (v.readReg64 (.gpr 20))).cells a = _
      rw [out, write64_outside _ _ _ _ (fun hit => noOutput (inside_action entry fits (offset := 48) (width := 8) (by omega) hit)),
        actionFrame a (fun h => noStack (.inr h)) noOutput noCount]
      exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) (fun h => noStack (.inl h))
    refine ⟨t, trace, .emitted entered rfl rfl actionReplay nz firstRun rfl rfl idDone.native
      secondRun rfl rfl recDone.native terminal returned, ?_, ?_,
      returned, running, unwind, regs, (fun a => mem.symm ▸ recDone.boundary.perms a), ?_, ?_, intact⟩
    · change 35 + actionTrace.length + idTrace.length + copyTrace.length ≤ 3046
      have firstLength : idTrace.length = 28 := by simpa [idLoan] using idDone.budget
      have secondLength : copyTrace.length ≤ 5 * cachedLength s + 4 := recDone.bound
      omega
    · intro enr cached
      obtain ⟨bytes, encoded, lengthEq, cacheBytes⟩ := cached.encoded
      unfold Result
      rw [reference_encoded _ _ _ encoded, lengthEq, Action.reference_fits fits]
      dsimp only [Option.map]
      refine ⟨?_, intact⟩
      have published := finish_record entry fits out lengthReg lengthEq cacheBytes added header afterStore idDone recDone
      unfold Published at published ⊢
      rw [mem]
      exact published
    · exact control.trans ((congrArg State.tpidrEl0 recDone.kept).trans
        ((congrArg State.tpidrEl0 idDone.kept).trans effects.1))
    · exact symbols.trans ((congrArg State.symtab recDone.kept).trans
        ((congrArg State.symtab idDone.kept).trans effects.2))
  · rw [if_neg fits] at contract
    have branch := reject_branch entry (boundary.callerImage entry) live resumed contract.1
    have cursor : AfterCursor s 28 (rejectState s v) := ⟨rfl, live, boundary.saved entry, sp⟩
    obtain ⟨t, terminal, returned, unwind, running, mem, regs, control, symbols⟩ := finish entry cursor
    let trace : Transcript := ⟨enterTrace s, actionTrace, [plain s 15], [], [], [], finishTrace s⟩
    have intact (a : Address) (outside : ¬LocalWrite s a) : t.mem.cells a = s.mem.cells a := by
      change t.mem = v.mem at mem
      rw [mem, contract.2 a (fun h => outside (.inr h))]
      exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) (fun h => outside (.inl h))
    refine ⟨t, trace, .dropped entered rfl rfl actionReplay contract.1 branch rfl rfl terminal returned, ?_, ?_,
      returned, running, unwind, regs, (fun a => mem.symm ▸ perms a), control.trans effects.1,
      symbols.trans effects.2, fun a outside _ _ => intact a outside⟩
    · change 23 + actionTrace.length + 0 + 0 ≤ 3046
      omega
    · intro enr cached
      obtain ⟨bytes, encoded, lengthEq, _⟩ := cached.encoded
      unfold Result
      rw [reference_encoded _ _ _ encoded, lengthEq, Action.reference_short (Nat.lt_of_not_ge fits)]
      exact intact

end Discv5.EmitFound.ARM64
