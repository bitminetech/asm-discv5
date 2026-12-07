import Proofs.Discv5CandidateInsertARM64Deterministic

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline

private theorem slot_public {a b : State} (pub : SamePublic a b) (i : Nat) : slot a i = slot b i := by
  unfold slot
  rw [pub.lookupAddress]

theorem nearer_public {a b : State} (pub : SamePublic a b) {i : Nat} (inside : i < count a) :
    nearerAt a i = nearerAt b i := by
  change decide (distance (identifier a.mem (node a)) (identifier a.mem (lookup a)) <
      distance (identifier a.mem (slot a i)) (identifier a.mem (lookup a))) =
    decide (distance (identifier b.mem (node b)) (identifier b.mem (lookup b)) <
      distance (identifier b.mem (slot b i)) (identifier b.mem (lookup b)))
  rw [pub.inputId, pub.targetId, pub.candidateIds i inside]

theorem index_public {a b : State} (pub : SamePublic a b) : insertIndex a = insertIndex b := by
  have position : ∀ i n, i+n ≤ count a → remainingPosition a i n = remainingPosition b i n := by
    intro i n
    induction n generalizing i with
    | zero => intro _; simp only [remainingPosition, List.range'_zero, List.takeWhile, List.length_nil, Nat.add_zero]
    | succ n ih =>
      intro fits
      have current := nearer_public pub (i := i) (by omega)
      cases comparison : nearerAt b i with
      | true => simp [remainingPosition, List.range'_succ, current, comparison]
      | false =>
        have tail := ih (i+1) (by omega)
        unfold remainingPosition at tail ⊢
        simp [List.range'_succ, current, comparison]
        omega
  unfold insertIndex
  rw [position 0 (count a) (by omega), pub.candidateCount]

theorem duplicate_public {a b : State} (pub : SamePublic a b) : duplicate a = duplicate b := by
  apply Bool.eq_iff_iff.mpr
  simp only [duplicate, alreadyKnown, active, List.any_map, List.any_eq_true]
  rw [← pub.candidateCount]
  constructor <;> rintro ⟨i, member, same⟩ <;> refine ⟨i, member, ?_⟩
  · change (identifier a.mem (slot a i) == identifier a.mem (node a)) = true at same
    rw [pub.candidateIds i (List.mem_range.mp member), pub.inputId] at same
    exact same
  · change (identifier a.mem (slot a i) == identifier a.mem (node a)) = true
    rw [pub.candidateIds i (List.mem_range.mp member), pub.inputId]
    exact same

theorem result_bit_public {a b : State} (pub : SamePublic a b) : (result a).1 = (result b).1 := by
  have self : isLocal a = isLocal b := by unfold isLocal; rw [pub.inputId, pub.localId]
  simp only [result_policy, self, duplicate_public pub, index_public pub]
  split <;> rfl

private theorem closer_public {a b : State} (pub : SamePublic a b) {i : Nat} (inside : i < count a) :
    canonicalCloserTrace a i = canonicalCloserTrace b i := by
  unfold canonicalCloserTrace
  rw [pub.pc, pub.nodeAddress, pub.lookupAddress, slot_public pub]
  apply congrArg (fun trace : List Discv5.Model.Closer.ARM64.Observation => event b.pc 29 :: trace.map closerAccess)
  unfold Discv5.Model.Closer.ARM64.callTrace
  apply congrArg ((closerAddress b.pc, none) :: ·)
  apply Discv5.Model.Closer.ARM64.loopTrace_congr
  intro j _ width
  have left := word_from_bytes (byte_equal_of_identifiers pub.inputId) (i := j) (by omega)
  have right := word_from_bytes (byte_equal_of_identifiers (pub.candidateIds i inside)) (i := j) (by omega)
  rw [pub.nodeAddress] at left
  rw [slot_public pub] at right
  exact ⟨left, right⟩

private theorem ordering_public {a b : State} (pub : SamePublic a b) (i n : Nat) (fits : i+n ≤ count a) :
    canonicalOrderTrace a i n = canonicalOrderTrace b i n := by
  induction n generalizing i with
  | zero => simp [canonicalOrderTrace, orderTestTrace, pub.pc]
  | succ n ih =>
    have inside : i < count a := by omega
    have decision := nearer_public pub inside
    have round : orderRoundTrace a i = orderRoundTrace b i := by
      simp [orderRoundTrace, orderTestTrace, prepareCloserTrace, finishProbeTrace, closer_public pub inside, decision, pub.pc]
    simp [canonicalOrderTrace, round, decision, ih (i+1) (by omega)]

private theorem epilogue_public {a b : State} (pub : SamePublic a b) : epilogue a = epilogue b := by
  simp [epilogue, restoreTrace, restoreEvent, frame, pub.pc, pub.sp]

private theorem shifts_public {a b : State} (pub : SamePublic a b) (last steps : Nat) :
    shiftTrace a last steps = shiftTrace b last steps := by
  induction steps generalizing last with
  | zero => simp [shiftTrace, shiftCheck, pub.pc]
  | succ steps ih =>
    simp [shiftTrace, shiftCheck, moveSlotTrace, shiftArguments, copyTrace, slot_public pub, pub.pc, ih]

private theorem install_public {a b : State} (pub : SamePublic a b) (i : Nat) : installTrace a i = installTrace b i := by
  have top : shiftTop a = shiftTop b := by unfold shiftTop; rw [pub.candidateCount]
  unfold installTrace
  rw [top, shifts_public pub, epilogue_public pub]
  simp [startShiftTrace, pub.candidateCount, placeTrace, placeArguments, copyTrace, clearTrace, countUpdateTrace,
    pub.pc, pub.nodeAddress, pub.lookupAddress, slot_public pub, countAddress, storeEvent]

theorem canonical_trace_public {a b : State} (pub : SamePublic a b) : canonicalTrace a = canonicalTrace b := by
  have self : isLocal a = isLocal b := by unfold isLocal; rw [pub.inputId, pub.localId]
  have orderTrace := ordering_public pub 0 (count a) (by omega)
  have post : rejectionTrace a = rejectionTrace b := by unfold rejectionTrace; rw [pub.pc, epilogue_public pub]
  have setup : prepareTrace a = prepareTrace b := by
    simp [prepareTrace, Discv5.Bucket.ARM64.setupTrace, Discv5.Bucket.ARM64.saveTrace,
      Discv5.Bucket.ARM64.stack, pub.pc, pub.sp, pub.scratchAddress]
  have localTrace : localCheckEvents a = localCheckEvents b := by
    simp [localCheckEvents, pub.pc, pub.localAddress, pub.nodeAddress]
  have order : orderTailTrace a = orderTailTrace b := by
    unfold orderTailTrace
    rw [orderTrace, pub.candidateCount, index_public pub, install_public pub, post]
    simp [startOrderTrace, countAddress, pub.pc, pub.lookupAddress]
  simp [canonicalTrace, setup, localTrace, self, duplicate_public pub, post, order,
    enterFindTrace, find_trace_public pub, pub.pc]

end Discv5.CandidateInsert.ARM64
