import Proofs.Discv5ChallengeFindX86_64Run

namespace Discv5.ChallengeFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in read_word_unchanged)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem equal_expiry {s t : Cpu} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) :
    expired (clock s) (slotData s i) = expired (clock t) (slotData t i) := by
  unfold expired
  rw [pin.publicClock, pin.sent i inside]

private theorem equal_id {s t : Cpu} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) :
    fieldMatches s i false = fieldMatches t i false := pin.idTests i inside

private theorem equal_ep {s t : Cpu} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) :
    fieldMatches s i true = fieldMatches t i true := pin.endpointTests i inside

private theorem equal_usable {s t : Cpu} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) :
    usable s i = usable t i := by
  unfold usable
  rw [pin.sent i inside, equal_expiry pin i inside]

private theorem equal_hit {s t : Cpu} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) :
    hit s i = hit t i := by
  unfold hit matchBoth
  rw [equal_usable pin i inside, equal_id pin i inside, equal_ep pin i inside]

private theorem equal_current {s t : Cpu} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) :
    currentSent s i = currentSent t i := by
  unfold currentSent
  rw [equal_expiry pin i inside, pin.sent i inside]

private theorem equal_round {s t : Cpu} (pin : PublicEq s t) (i : Nat) (inside : i < slotCount) (spare : Spare) :
    roundTrace s i spare = roundTrace t i spare := by
  have sentEq (k : Nat) : sentAddress s k = sentAddress t k := by simp only [sentAddress, pin.tableAddress]
  have free : freeTrace s spare = freeTrace t spare := by
    cases spare with
    | none => simp [freeTrace, event, pin.pc]
    | some pair => obtain ⟨j, old⟩ := pair; simp [freeTrace, event, pin.pc, sentEvent, sentEq, readEvent]
  have live : occupiedTrace s i spare = occupiedTrace t i spare := by
    cases spare with
    | none => simp [occupiedTrace, event, pin.pc]
    | some pair =>
      obtain ⟨j, old⟩ := pair
      simp [occupiedTrace, rankingTrace, event, pin.pc, sentEvent, sentEq, readEvent, pin.sent i inside]
  unfold roundTrace matchTrace matchBoth expiryTrace idTrace endpointTrace sentEvent event readEvent writeEvent
  rw [equal_usable pin i inside, equal_id pin i inside, equal_ep pin i inside, pin.sent i inside,
    equal_expiry pin i inside, pin.pc, sentEq, pin.tableAddress, pin.identifierAddress, pin.endpointAddress, free, live]
  simp only [spillAddress, pin.stack]

private theorem scan_public {s t : Cpu} (pin : PublicEq s t) (count i : Nat) (bound : i + count ≤ slotCount)
    (spare : Spare) : scanTrace s count i spare = scanTrace t count i spare := by
  induction count generalizing i spare with
  | zero => simp [scanTrace, choiceTrace, pin.fallback, pin.pc, event, readEvent, spillAddress, pin.stack]
  | succ count ih =>
    have inside : i < slotCount := by omega
    simp only [scanTrace, equal_round pin i inside, equal_hit pin i inside,
      equal_current pin i inside, advanceTrace, event, pin.pc, ih (i + 1) (by omega)]

private theorem search_public {s t : Cpu} (pin : PublicEq s t) (count i : Nat) (bound : i + count ≤ slotCount)
    (spare : Spare) : searchFrom s count i spare = searchFrom t count i spare := by
  induction count generalizing i spare with
  | zero => simp [searchFrom, search, pin.fallback]
  | succ count ih =>
    have inside : i < slotCount := by omega
    simp only [search_unroll, equal_hit pin i inside, equal_current pin i inside, clearedNow,
      equal_expiry pin i inside, ih (i + 1) (by omega)]

theorem public_result {s t : Cpu} (pin : PublicEq s t) : resultAddress s = resultAddress t := by
  have answer : reference (slotData s) (request s) (endpointBytes s) (clock s) (any s) =
    reference (slotData t) (request t) (endpointBytes t) (clock t) (any t) :=
    search_public pin slotCount 0 (by simp) none
  rw [resultAddress, resultAddress, answer, pin.tableAddress]

theorem public_trace {s t : Cpu} (pin : PublicEq s t) : fullTrace s = fullTrace t := by
  have core := scan_public pin slotCount 0 (by simp) none
  have first : prepareTrace s = prepareTrace t := by
    simp only [prepareTrace, contextTrace, entryWordsTrace, seedTrace, prologueTrace, prologueEvent,
      spillAddress, pin.pc, pin.stack, pin.contextAddress, pin.clockAddress, event, readEvent, writeEvent]
  have last : restoreTrace s = restoreTrace t := by
    simp only [restoreTrace, spillAddress, pin.pc, pin.stack, event, readEvent]
  simp only [fullTrace, first, core, last]

theorem peer_public {a : Authority} {s : Cpu} (entry : Entry a s) (other : Mem)
    (stable : StableLoan s other) : PublicEq s {s with mem := other} := by
  let t := {s with mem := other}
  have stateWord : other.readSize .q (context s) = s.mem.readSize .q (context s) := by
    apply read_word_unchanged
    intro i inside
    exact stable _ (Or.inr (Or.inl (offset_in (context_valid entry) inside)))
  have returnWord : other.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
    apply read_word_unchanged
    intro i inside
    exact stable _ (.inr (.inr (.inr (.inr (.inr (.inr (.inl (offset_in entry.returnSlotValid inside))))))))
  have tableEq : table t = table s := by
    unfold table
    change other.readSize .q (context s) + BitVec.ofNat 64 challengesOffset = _
    rw [stateWord]
  have used (i : Nat) (inside : i < slotCount) :
      (slotData t i).sent = (slotData s i).sent := by
    dsimp only [slotData]
    rw [tableEq]
    apply read_word_unchanged
    intro j within
    exact stable _ (.inr (.inr (.inr (.inl (table_span entry inside (off := 64) (width := 8) (by decide) j within)))))
  have testSame (i : Nat) (inside : i < slotCount) (ep : Bool) :
      fieldMatches t i ep = fieldMatches s i ep := by
    have slotEq (j : Nat) (within : j < 32) : slotBytes t i ep j = slotBytes s i ep j := by
      cases ep
      · change other.read (slotAddress (table t) i + 0#64 + BitVec.ofNat 64 j) = _
        rw [tableEq]
        exact stable _ (.inr (.inr (.inr (.inl
          (table_span entry inside (off := 0) (width := 32) (by decide) j within)))))
      · change other.read (slotAddress (table t) i + 32#64 + BitVec.ofNat 64 j) = _
        rw [tableEq]
        exact stable _ (.inr (.inr (.inr (.inl
          (table_span entry inside (off := 32) (width := 32) (by decide) j within)))))
    have inputEq (j : Nat) (within : j < 32) : inputBytes t ep j = inputBytes s ep j := by
      cases ep
      · exact stable _ (.inr (.inr (.inl (offset_in entry.needleValid within))))
      · exact stable _ (.inr (.inr (.inr (.inr (.inl (offset_in entry.endpointValid within))))))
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
    apply read_word_unchanged
    intro j inside
    exact stable _ (.inr (.inr (.inr (.inr (.inr (.inr (.inr (offset_in (clock_valid entry) inside))))))))
  exact ⟨rfl, rfl, returnWord.symm, rfl, rfl, rfl, tableEq.symm, rfl, sameClock.symm, rfl,
    fun i hi => (used i hi).symm, fun i hi => (testSame i hi false).symm, fun i hi => (testSame i hi true).symm⟩

end Discv5.ChallengeFind.X86_64
