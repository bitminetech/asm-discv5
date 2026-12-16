import Proofs.Discv5SendPacketARM64Packet

namespace Discv5.SendPacket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (write64_outside)
open Discv5.Copy.ARM64 (Within)

set_option maxRecDepth 5000
set_option maxHeartbeats 2500000

theorem run_with_platform {actual : Nat} {s : State} (action : CheckedAction) (copy : CheckedCopy) (entry : Entry actual s) :
    ∃ t trace, Completed s t trace ∧ trace.length ≤ executionBound s ∧
      (∀ destination padding packet, Inputs s destination padding packet → Result s t destination padding packet) ∧
      t.pc = continuation s ∧ t.status = .Running ∧ t.sp = s.sp ∧ Nonvolatile s t ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab ∧
      (∀ a, ¬LocalWrite s a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a → t.mem.cells a = s.mem.cells a) ∧
      (∃ v tr, Discv5.Action.ARM64.Completed (actionEntryState s) v tr ∧
        platformFields t = platformFields v) := by
  obtain ⟨v, actionTrace, actionReplay, actionLength, result, resumed, live, sp, sourceReg, listReg, lengthReg, perms⟩ :=
    invoke_action action entry
  obtain ⟨boundary, contract⟩ := action_result entry result perms
  have entered := prepare entry
  have effects := action.effects actual (actionEntryState s) v actionTrace (action_caller entry) actionReplay
  by_cases fits : Fits s
  · rw [if_pos fits] at contract
    obtain ⟨out, added, header, actionFrame⟩ := contract
    have minimum := (packet_length_bounds (packetLength s)).1
    have nz : v.readReg64 .x0 ≠ 0#64 := out.symm ▸ output_positive entry fits
    have first := endpoint_spec entry out sourceReg live sp
    have firstRun := payload entry (boundary.callerImage entry) live resumed nz
    obtain ⟨w, endpointTrace, endpointDone⟩ := invoke_copy (c := endpointEntry s v) copy entry boundary fits first
    obtain ⟨out₂, list₂, count₂⟩ := endpoint_keeps endpointDone.kept out listReg lengthReg
    have sp₂ : w.sp = (stack s).base := (congrArg State.sp endpointDone.kept).trans sp
    have second := packet_spec entry out₂ list₂ count₂ endpointDone.native.2.2 sp₂
    have between : Boundary s (copyEntryState s w).mem := copy_boundary entry endpointDone.boundary fits out₂
    have writable : w.mem.canWrite (w.readReg64 (.gpr 22) + 48#64) 8 = true := by
      rw [out₂]
      exact payload_writable entry endpointDone.boundary fits 48 8 (by omega)
    have secondRun := packet_setup entry (endpointDone.boundary.callerImage entry)
      (between.callerImage entry) endpointDone.native.2.2 endpointDone.resume writable
    obtain ⟨x, copyTrace, recDone⟩ := invoke_copy copy entry between fits second
    have sp₃ : x.sp = (stack s).base := (congrArg State.sp recDone.kept).trans sp₂
    have cursor : AfterCursor s 27 x := ⟨recDone.resume, recDone.native.2.2, recDone.boundary.saved entry, sp₃⟩
    obtain ⟨t, terminal, returned, unwind, running, mem, regs, control, symbols, platform⟩ := finish entry cursor
    let trace : Transcript := ⟨enterTrace s, actionTrace, payloadTrace s, endpointTrace, packetTrace s w, copyTrace, finishTrace s⟩
    have intact (a : Address) (noStack : ¬LocalWrite s a)
        (noOutput : ¬(actionBytes s).Contains a) (noCount : ¬(usedWord s).Contains a) : t.mem.cells a = s.mem.cells a := by
      rw [mem, recDone.outside a (fun h => noOutput (inside_action entry fits minimum h))]
      change (w.mem.write64 (w.readReg64 (.gpr 22) + 48#64) (w.readReg64 (.gpr 21))).cells a = _
      rw [out₂, write64_outside _ _ _ _ (fun hit => noOutput (inside_action entry fits (offset := 48) (width := 8) (by omega) hit)),
        endpointDone.outside a (fun h => noOutput (inside_action entry fits (offset := 16) (width := 32) (by omega) h))]
      change v.mem.cells a = _
      rw [actionFrame a (fun h => noStack (.inr h)) noOutput noCount]
      exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) (fun h => noStack (.inl h))
    refine ⟨t, trace, .emitted entered rfl rfl actionReplay nz firstRun rfl rfl endpointDone.native
      secondRun rfl rfl recDone.native terminal returned, ?_, ?_,
      returned, running, unwind, regs, (fun a => mem.symm ▸ recDone.boundary.perms a), ?_, ?_, intact,
      v, actionTrace, actionReplay, ?_⟩
    · change 34 + actionTrace.length + endpointTrace.length + copyTrace.length ≤ executionBound s
      have firstLength : endpointTrace.length = 28 := by simpa [endpoint] using endpointDone.budget
      have secondLength : copyTrace.length ≤ 5 * packetLength s + 4 := recDone.bound
      unfold executionBound
      omega
    · intro destination padding packet inputs
      unfold Result reference
      rw [inputs.packetLength, Action.reference_fits fits]
      dsimp only [Option.map]
      refine ⟨?_, intact⟩
      have published := finish_packet entry fits out₂ count₂ inputs added header boundary between endpointDone recDone
      unfold Published at published ⊢
      rw [mem]
      exact published
    · exact control.trans ((congrArg State.tpidrEl0 recDone.kept).trans
        ((congrArg State.tpidrEl0 endpointDone.kept).trans effects.1))
    · exact symbols.trans ((congrArg State.symtab recDone.kept).trans
        ((congrArg State.symtab endpointDone.kept).trans effects.2))
    · have endCopy := congrArg platformFields recDone.kept
      have firstCopy := congrArg platformFields endpointDone.kept
      have last : platformFields x = platformFields w := endCopy
      have before : platformFields w = platformFields v := firstCopy
      exact platform.trans (last.trans before)
  · rw [if_neg fits] at contract
    have branch := reject_branch entry (boundary.callerImage entry) live resumed contract.1
    have cursor : AfterCursor s 27 (rejectState s v) := ⟨rfl, live, boundary.saved entry, sp⟩
    obtain ⟨t, terminal, returned, unwind, running, mem, regs, control, symbols, platform⟩ := finish entry cursor
    let trace : Transcript := ⟨enterTrace s, actionTrace, [plain s 16], [], [], [], finishTrace s⟩
    have intact (a : Address) (outside : ¬LocalWrite s a) : t.mem.cells a = s.mem.cells a := by
      change t.mem = v.mem at mem
      rw [mem, contract.2 a (fun h => outside (.inr h))]
      exact stack_prefix_outside entry (by rw [Discv5.Bucket.ARM64.saved_length]; decide) (fun h => outside (.inl h))
    refine ⟨t, trace, .dropped entered rfl rfl actionReplay contract.1 branch rfl rfl terminal returned, ?_, ?_,
      returned, running, unwind, regs, (fun a => mem.symm ▸ perms a), control.trans effects.1,
      symbols.trans effects.2, (fun a outside _ _ => intact a outside),
      v, actionTrace, actionReplay, platform⟩
    · change 24 + actionTrace.length + 0 + 0 ≤ executionBound s
      unfold executionBound
      omega
    · intro destination padding packet inputs
      unfold Result reference
      rw [inputs.packetLength, Action.reference_short (Nat.lt_of_not_ge fits)]
      exact intact

theorem run {actual : Nat} {s : State} (action : CheckedAction) (copy : CheckedCopy) (entry : Entry actual s) :
    ∃ t trace, Completed s t trace ∧ trace.length ≤ executionBound s ∧
      (∀ destination padding packet, Inputs s destination padding packet → Result s t destination padding packet) ∧
      t.pc = continuation s ∧ t.status = .Running ∧ t.sp = s.sp ∧ Nonvolatile s t ∧
      (∀ a, t.mem.perm a = s.mem.perm a) ∧ t.tpidrEl0 = s.tpidrEl0 ∧ t.symtab = s.symtab ∧
      (∀ a, ¬LocalWrite s a → ¬(actionBytes s).Contains a → ¬(usedWord s).Contains a → t.mem.cells a = s.mem.cells a) := by
  obtain ⟨t,trace,done,bound,result,pc,live,sp,regs,perm,tls,syms,frame,_⟩ :=
    run_with_platform action copy entry
  exact ⟨t,trace,done,bound,result,pc,live,sp,regs,perm,tls,syms,frame⟩

end Discv5.SendPacket.ARM64
