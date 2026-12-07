import Proofs.Discv5EmitDoneARM64Record

namespace Discv5.EmitDone.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in write64_outside)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 5000
set_option maxHeartbeats 950000

theorem run {actual : Nat} {s : State} (action : CheckedAction) (copy : CheckedCopy) (entry : Entry actual s) :
    ∃ t trace, Completed s t trace ∧ trace.length ≤ 317 ∧ Result s t ∧
      t.pc = continuation s ∧ t.status = .Running ∧ t.sp = s.sp ∧ Nonvolatile s t ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab := by
  obtain ⟨v, actionTrace, actionReplay, actionLength, result, resumed, live, sp, source, count, perms⟩ :=
    invoke_action action entry
  obtain ⟨boundary, contract⟩ := action_result entry result perms
  have entered := prepare entry
  have effects := action.effects actual (actionEntryState s) v actionTrace (action_caller entry) actionReplay
  by_cases fits : Fits s
  · rw [if_pos fits] at contract
    obtain ⟨out, added, header, actionFrame⟩ := contract
    have writable : v.mem.canWrite (v.readReg64 .x0 + 48#64) 8 = true := by
      rw [out]
      exact payload_writable entry boundary fits 48 8 (by decide)
    have nz : v.readReg64 .x0 ≠ 0#64 := out.symm ▸ output_positive entry fits
    have foundReady := copy_boundary entry boundary fits out
    have transferred := payload entry (boundary.callerImage entry) (foundReady.callerImage entry) live resumed writable nz
    obtain ⟨w, copyTrace, copyReplay, copyLength, at19, stack, copied, copyFrame, copyPerms⟩ :=
      invoke_copy copy entry foundReady fits out source live sp
    have inCopy {a : Address} (hit : Within ((actionBytes s).base + 16#64) 32 a) : (actionBytes s).Contains a := by
      obtain ⟨i, fit, rfl⟩ := hit
      rw [BitVec.add_assoc, show 16#64 = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]
      exact offset_in (action_extent_valid entry fits) (by change 16 + i < 56; omega)
    have inStore {a : Address} (hit : Within ((actionBytes s).base + 48#64) 8 a) : (actionBytes s).Contains a := by
      obtain ⟨i, fit, rfl⟩ := hit
      rw [BitVec.add_assoc, show 48#64 = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
      exact offset_in (action_extent_valid entry fits) (by change 48 + i < 56; omega)
    have stored : (foundStore v).mem = v.mem.write64 ((actionBytes s).base + 48#64) (found s) := by
      change v.mem.write64 (v.readReg64 .x0 + 48#64) (v.readReg64 (.gpr 20)) = _
      rw [out, count]
    have copyBoundary : Boundary s w.mem := ⟨copyPerms, fun a noStack noLoan =>
      (copyFrame a (fun hit => noLoan (action_inside_loan entry fits a (inCopy hit)))).trans (foundReady.cells a noStack noLoan)⟩
    have copyKept := (copy.effects (copyEntryState s v) w copyTrace
      (call_copy_entry entry foundReady fits out source live sp) copyReplay).1
    have cursor : AfterCursor s 19 w := ⟨at19, copyReplay.2.2, copyBoundary.saved entry, stack⟩
    obtain ⟨t, finalReplay, returned, unwind, running, mem, regs, control, symbols⟩ := finish entry cursor
    let trace : Transcript := ⟨enterTrace s, actionTrace, payloadTrace s v, copyTrace, finishTrace s⟩
    refine ⟨t, trace, .emitted entered rfl rfl actionReplay nz transferred rfl rfl copyReplay finalReplay returned,
      ?_, ?_, returned, running, unwind, regs, (fun a => mem.symm ▸ copyPerms a), ?_, ?_⟩
    · change 26 + actionTrace.length + copyTrace.length ≤ 317
      omega
    · unfold Result reference
      rw [Action.reference_fits fits]
      refine ⟨?_, ?_⟩
      · have published := finish_record entry fits out count added header foundReady copied copyFrame
        unfold Published at published ⊢
        rw [mem]
        exact published
      · intro a noStack noOutput noCount
        rw [mem, copyFrame a (fun hit => noOutput (inCopy hit)), stored,
          write64_outside _ _ _ _ (fun hit => noOutput (inStore hit)), actionFrame a (fun h => noStack (.inr h)) noOutput noCount]
        exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) (fun h => noStack (.inl h))
    · exact control.trans ((congrArg State.tpidrEl0 copyKept).trans effects.1)
    · exact symbols.trans ((congrArg State.symtab copyKept).trans effects.2)
  · rw [if_neg fits] at contract
    have branch := reject_branch entry (boundary.callerImage entry) live resumed contract.1
    have cursor : AfterCursor s 19 (rejectState s v) := ⟨rfl, live, boundary.saved entry, sp⟩
    obtain ⟨t, finalReplay, returned, unwind, running, mem, regs, control, symbols⟩ := finish entry cursor
    let trace : Transcript := ⟨enterTrace s, actionTrace, [plain s 13], [], finishTrace s⟩
    refine ⟨t, trace, .dropped entered rfl rfl actionReplay contract.1 branch rfl rfl finalReplay returned,
      ?_, ?_, returned, running, unwind, regs, (fun a => mem.symm ▸ perms a), ?_, ?_⟩
    · change 21 + actionTrace.length + 0 ≤ 317
      omega
    · unfold Result reference
      rw [Action.reference_short (Nat.lt_of_not_ge fits)]
      intro a outside
      change t.mem = v.mem at mem
      rw [mem, contract.2 a (fun h => outside (.inr h))]
      exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) (fun h => outside (.inl h))
    · exact control.trans effects.1
    · exact symbols.trans effects.2

end Discv5.EmitDone.ARM64
