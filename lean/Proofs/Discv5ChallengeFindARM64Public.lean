import Proofs.Discv5ChallengeFindARM64Run

namespace Discv5.ChallengeFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (setupTrace saveTrace offset_in)
open Discv5.ENREndpoint.ARM64 (read64_same)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem equal_expiry {s t : State} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) :
    expired (clock s) (slotData s i) = expired (clock t) (slotData t i) := by
  unfold expired
  rw [pin.publicClock, pin.sent i inside]

private theorem equal_id {s t : State} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) :
    fieldMatches s i false = fieldMatches t i false := pin.idTests i inside

private theorem equal_ep {s t : State} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) :
    fieldMatches s i true = fieldMatches t i true := pin.endpointTests i inside

private theorem equal_usable {s t : State} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) :
    usable s i = usable t i := by
  unfold usable
  rw [pin.sent i inside, equal_expiry pin i inside]

private theorem equal_hit {s t : State} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) :
    hit s i = hit t i := by
  unfold hit matchBoth
  rw [equal_usable pin i inside, equal_id pin i inside, equal_ep pin i inside]

private theorem equal_current {s t : State} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) :
    currentSent s i = currentSent t i := by
  unfold currentSent
  rw [equal_expiry pin i inside, pin.sent i inside]

private theorem equal_round {s t : State} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) (spare : Spare) :
    roundTrace s i spare = roundTrace t i spare := by
  have sentEq (k : Nat) : sentAddress s k = sentAddress t k := by simp only [sentAddress, pin.tableAddress]
  have free : freeTrace s spare = freeTrace t spare := by
    cases spare with
    | none => simp [freeTrace, event, pin.pc]
    | some pair => obtain ⟨j, old⟩ := pair; simp [freeTrace, event, pin.pc, sentEvent, sentEq]
  have live : occupiedTrace s i spare = occupiedTrace t i spare := by
    cases spare with
    | none => simp [occupiedTrace, event, pin.pc]
    | some pair =>
      obtain ⟨j, old⟩ := pair
      simp [occupiedTrace, rankingTrace, event, pin.pc, sentEvent, sentEq, pin.sent i inside]
  unfold roundTrace matchTrace matchBoth expiryTrace idTrace endpointTrace clearEvent sentEvent event
  rw [equal_usable pin i inside, equal_id pin i inside, equal_ep pin i inside, pin.sent i inside,
    equal_expiry pin i inside, pin.pc, sentEq, pin.tableAddress, pin.identifierAddress, pin.endpointAddress, free, live]

private theorem scan_public {s t : State} (pin : PublicEq s t) (count i : Nat) (bound : i + count ≤ slotCount)
    (spare : Spare) : scanTrace s count i spare = scanTrace t count i spare := by
  induction count generalizing i spare with
  | zero => simp [scanTrace, choiceTrace, pin.fallback, pin.pc, event]
  | succ count ih =>
    have inside : i < slotCount := by omega
    simp only [scanTrace, equal_round pin i inside, equal_hit pin i inside,
      equal_current pin i inside, advanceTrace, event, pin.pc, ih (i + 1) (by omega)]

private theorem search_public {s t : State} (pin : PublicEq s t) (count i : Nat) (bound : i + count ≤ slotCount)
    (spare : Spare) : searchFrom s count i spare = searchFrom t count i spare := by
  induction count generalizing i spare with
  | zero => simp [searchFrom, search, pin.fallback]
  | succ count ih =>
    have inside : i < slotCount := by omega
    simp only [search_unroll, equal_hit pin i inside, equal_current pin i inside, clearedNow,
      equal_expiry pin i inside, ih (i + 1) (by omega)]

theorem public_result {s t : State} (pin : PublicEq s t) : resultAddress s = resultAddress t := by
  have answer : reference (slotData s) (request s) (endpointBytes s) (clock s) (any s) =
    reference (slotData t) (request t) (endpointBytes t) (clock t) (any t) :=
    search_public pin slotCount 0 (by simp) none
  rw [resultAddress, resultAddress, answer, pin.tableAddress]

theorem public_trace {s t : State} (pin : PublicEq s t) : fullTrace s = fullTrace t := by
  have core := scan_public pin slotCount 0 (by simp) none
  have stackBase : (Discv5.Bucket.ARM64.stack s).base = (Discv5.Bucket.ARM64.stack t).base := pin.stack
  have first : prepareTrace s = prepareTrace t := by
    unfold prepareTrace scratchTrace setupTrace
    simp only [contextTrace, offsetTrace, setupLoopTrace, saveTrace, stackBase, pin.pc, pin.contextAddress,
      pin.clockAddress, event]
  have last : finishTrace s = finishTrace t := by
    unfold finishTrace
    simp only [restoreTrace, restoreEvent, pin.pc, pin.stack]
  simp only [fullTrace, first, core, last]

private theorem read8_same (m n : Memory) (a : Address) (same : m.cells a = n.cells a) :
    m.read8 a = n.read8 a :=
  congrArg (fun c => match c with | some (_, v) => v | none => 0#8) same

theorem peer_public {s : State} (entry : Entry s) (other : Memory) (stable : StableLoan s other) :
    PublicEq s {s with mem := other} := by
  let t := {s with mem := other}
  have stateWord : other.read64 (context s) = s.mem.read64 (context s) := by
    apply read64_same
    intro i inside
    exact stable _ (Or.inr (Or.inl (offset_in (context_valid entry) inside)))
  have tableEq : table t = table s := by
    unfold table
    change other.read64 (context s) + BitVec.ofNat 64 challengesOffset = _
    rw [stateWord]
  have used (i : Nat) (inside : i < slotCount) :
      (slotData t i).sent = (slotData s i).sent := by
    unfold slotData readSlot
    rw [tableEq]
    apply read64_same
    intro j within
    exact stable _ (.inr (.inr (.inr (.inl (table_span entry inside (off := 64) (w := 8) (by decide) j within)))))
  have testSame (i : Nat) (inside : i < slotCount) (ep : Bool) :
      fieldMatches t i ep = fieldMatches s i ep := by
    have slotEq (j : Nat) (within : j < 32) : slotBytes t i ep j = slotBytes s i ep j := by
      cases ep
      · change other.read8 (slotAddress (table t) i + 0#64 + BitVec.ofNat 64 j) = _
        rw [tableEq]
        exact read8_same _ _ _ (stable _ (.inr (.inr (.inr (.inl
          (table_span entry inside (off := 0) (w := 32) (by decide) j within))))))
      · change other.read8 (slotAddress (table t) i + 32#64 + BitVec.ofNat 64 j) = _
        rw [tableEq]
        exact read8_same _ _ _ (stable _ (.inr (.inr (.inr (.inl
          (table_span entry inside (off := 32) (w := 32) (by decide) j within))))))
    have inputEq (j : Nat) (within : j < 32) : inputBytes t ep j = inputBytes s ep j := by
      cases ep
      · exact read8_same _ _ _ (stable _ (.inr (.inr (.inl (offset_in entry.needleValid within)))))
      · exact read8_same _ _ _ (stable _ (.inr (.inr (.inr (.inr (.inl (offset_in entry.endpointValid within)))))))
    unfold fieldMatches fieldResult
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    change (Discv5.Reference.byteEqual (slotBytes t i ep) (inputBytes t ep) 32 = 1) ↔
      (Discv5.Reference.byteEqual (slotBytes s i ep) (inputBytes s ep) 32 = 1)
    rw [Discv5.Reference.byteEqual_eq_one_iff, Discv5.Reference.byteEqual_eq_one_iff]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro within
    rw [slotEq j within, inputEq j within]
  have sameClock : clock t = clock s := by
    apply read64_same
    intro j inside
    exact stable _ (.inr (.inr (.inr (.inr (.inr (.inr (offset_in (clock_valid entry) inside)))))))
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, tableEq.symm, rfl, sameClock.symm, rfl,
    fun i hi => (used i hi).symm, fun i hi => (testSame i hi false).symm, fun i hi => (testSame i hi true).symm⟩

end Discv5.ChallengeFind.ARM64
