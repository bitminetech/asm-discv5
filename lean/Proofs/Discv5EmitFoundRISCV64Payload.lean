import Proofs.Discv5EmitFoundRISCV64Bytes

namespace Discv5.EmitFound.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 6000
set_option maxHeartbeats 1000000

theorem run_emitted_payload {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry p actual s base) (fits : Fits p s) :
    ∃ t trace, Completed base s t trace ∧
      (∀ i < 32, (view p t).byteAt ((destinationId p s).base + BitVec.ofNat 64 i) = targetContents p s i) ∧
      (∀ record, Cache p s record → ∃ bytes, record.encode = .ok bytes ∧
        ∀ i < bytes.size, (view p t).byteAt ((destinationData p s).base + BitVec.ofNat 64 i) = bytes[i]!.toBitVec) ∧
      mappedBytes (view p t) (countRegion p s).base 8 = BitVec.ofNat 64 (reservation p s).usedAfter ∧
      mappedBytes (view p t) (lengthAddress p s) 8 = BitVec.ofNat 64 (cachedLength p s) ∧
      (∀ i < 16, (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) = (reservation p s).byte i) ∧
      (∀ i, 56 + cachedLength p s ≤ i → i < length (cachedLength p s) →
        (view p t).byteAt ((outputRegion p s).base + BitVec.ofNat 64 i) = 0#8) ∧
      (∀ phys, ¬ privatePhysical p s phys → ¬ outputPhysical p s phys → t.mem[phys.toNat]? = s.mem[phys.toNat]?) := by
  obtain ⟨a, actionTrace, actionRun, _, actionReturned⟩ := action_run action entry
  have outcome := action_invocation_result entry actionReturned
  rw [if_pos fits] at outcome
  have nonzero : a.regs.get? .x10 ≠ some 0#64 := by
    rw [outcome.1]
    exact fun eq => nonzero_action_output entry fits (Option.some.inj eq)
  obtain ⟨b, idReplay, idReady, idRegisters, idSaved, idMem⟩ := prepare_id_copy entry actionReturned fits
  obtain ⟨c, idEvents, idCall, _, idResult⟩ := invoke_copy copy entry fits idReady (id_loans entry fits)
  obtain ⟨d, dataReplay, dataReady, dataSaved, dataMem⟩ := prepare_data_copy entry fits idRegisters idSaved idResult
  obtain ⟨e, dataEvents, dataCall, _, dataResult⟩ := invoke_copy copy entry fits dataReady (data_loans entry fits)
  have ready : ReturnReady p s e base := by
    refine ⟨?_, dataResult.sp, dataResult.frame, dataResult.stack entry fits (data_loans entry fits) dataSaved⟩
    exact dataResult.pc
  let t := returned s e base
  let trace : Transcript := ⟨enterActionTrace s base, actionTrace, idTrace p s base, idEvents,
    dataTrace s base, dataEvents, returnTrace s base⟩
  have same (a : Address) : (view p t).byteAt a = (view p e).byteAt a := by
    change (t.mem[(p.physical a).toNat]?).getD 0 = (e.mem[(p.physical a).toNat]?).getD 0
    rw [show t.mem = e.mem from returned_mem _ _ _]
  refine ⟨t, trace, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Completed.emitted (prepare_action entry).1 (prepare_action entry).2.pc
      (action_link (prepare_action entry).2) actionRun nonzero idReplay idReady.pc
      (copy_region_arguments idReady (id_loans entry fits)).2.2 idCall dataReplay dataReady.pc
      (copy_region_arguments dataReady (data_loans entry fits)).2.2 dataCall (return_path entry ready).1
    exact read_put _ _ _
  · intro i inside
    rw [same, identifier_survives entry fits dataMem dataResult i inside]
    exact copied_identifier_bytes entry fits idReady idResult i inside
  · intro record cached
    obtain ⟨bytes, encoded, size, source⟩ := cached.encoded
    refine ⟨bytes, encoded, ?_⟩
    intro i inside
    rw [same]
    exact copied_record_bytes entry fits dataReady dataResult size source i inside
  · have views : view p t = view p e := by
      unfold view
      rw [show t.mem = e.mem from returned_mem _ _ _]
    rw [views, copied_count_word entry fits idMem idResult dataMem dataResult]
    exact outcome.2.1
  · have views : view p t = view p e := by
      unfold view
      rw [show t.mem = e.mem from returned_mem _ _ _]
    rw [views, copied_length_word entry fits idMem idResult dataMem dataResult]
    unfold cachedLength
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  · intro i inside
    have bound := rounded_ge (cachedLength p s)
    change 56 + cachedLength p s ≤ length (cachedLength p s) at bound
    rw [same, untouched_output_index entry fits idMem idResult dataMem dataResult (by omega) (.inl inside)]
    exact outcome.2.2.1 i (by omega)
  · intro i lower inside
    rw [same, untouched_output_index entry fits idMem idResult dataMem dataResult inside (.inr lower)]
    have initial := outcome.2.2.1 i inside
    unfold Action.Reservation.byte at initial
    rw [if_neg (by omega : ¬ i < 8), if_neg (by unfold Action.actionHeader; omega)] at initial
    exact initial
  · intro phys noStack noOutput
    rw [show t.mem = e.mem from returned_mem _ _ _]
    exact emitted_outside entry fits actionReturned idMem idResult dataMem dataResult noStack noOutput

theorem run_emitted_reference {p : Placement} {s : Machine} {actual : Nat} {base : Address}
    (action : CheckedAction) (copy : CheckedCopy) (entry : Entry p actual s base) (fits : Fits p s) :
    ∃ t trace, Completed base s t trace ∧ ∀ record, Cache p s record → Result p s t record := by
  obtain ⟨t, trace, done, identifiers, payload, count, word, header, padding, outside⟩ :=
    run_emitted_payload action copy entry fits
  refine ⟨t, trace, done, ?_⟩
  intro record cached
  obtain ⟨bytes, encoded, size, _⟩ := cached.encoded
  obtain ⟨copiedBytes, encodedCopy, copied⟩ := payload record cached
  have equal : copiedBytes = bytes := Except.ok.inj (encodedCopy.symm.trans encoded)
  subst copiedBytes
  unfold Result expected
  rw [reference_encoded _ _ _ encoded, size, Action.reference_fits fits]
  dsimp only [Option.map]
  refine ⟨?_, outside⟩
  refine ⟨count, header, ?_, ?_, ?_, ?_⟩
  · intro i inside
    exact identifiers i inside
  · rw [size]
    exact word
  · intro i inside
    exact copied i inside
  · intro i lower inside
    change dataOffset + bytes.size ≤ i at lower
    rw [size] at lower
    exact padding i lower inside

end Discv5.EmitFound.RISCV64
