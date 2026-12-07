import Proofs.Discv5SessionFindX86_64Run

namespace Discv5.SessionFind.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in read_word_unchanged)

set_option maxRecDepth 15000
set_option linter.unusedSimpArgs false

private theorem search_lower (slots : Nat → Slot) (needle ep : Nat → BitVec 8)
    (index count found : Nat) (located : search slots needle ep index count = some found) :
    index ≤ found := by
  induction count generalizing index with
  | zero => simp [search] at located
  | succ count ih =>
    simp only [search] at located
    split at located
    · exact Nat.le_of_eq (Option.some.inj located)
    · have next := ih (index + 1) located
      omega

private theorem probe_public {s t : Cpu} (pin : PublicEq s t) (i : Nat) (within : i < slotCount) :
    probeTrace s i = probeTrace t i := by
  have idSame : fieldMatches s i false = fieldMatches t i false := pin.idTests i within
  dsimp only [probeTrace]
  have layout : occupied s.mem (slotAddress (table s) i) = occupied t.mem (slotAddress (table t) i) := pin.layout i within
  rw [layout, idSame]
  simp only [idTrace, endpointTrace, event, pin.pc, pin.tableAddress, pin.identifierAddress, pin.endpointAddress, spillAddress, pin.stack, readEvent]

private theorem scan_public {s t : Cpu} (pin : PublicEq s t) (i count : Nat) (bound : i + count ≤ slotCount)
    (answer : search (slotData s) (request s) (endpointBytes s) i count = search (slotData t) (request t) (endpointBytes t) i count) :
    scanTrace s i count = scanTrace t i count := by
  induction count generalizing i with
  | zero => simp [scanTrace, event, pin.pc]
  | succ count ih =>
    have inside : i < slotCount := by omega
    have prefixEq := probe_public pin i inside
    cases a : qualifies (request s) (endpointBytes s) (slotData s i) <;>
      cases b : qualifies (request t) (endpointBytes t) (slotData t i)
    · have rest : search (slotData s) (request s) (endpointBytes s) (i + 1) count =
          search (slotData t) (request t) (endpointBytes t) (i + 1) count := by
        simpa [search, a, b] using answer
      have traceEq := ih (i + 1) (by omega) rest
      simp only [scanTrace, a, b, Bool.false_eq_true, if_false, prefixEq, traceEq, event, pin.pc]
    · have no : search (slotData s) (request s) (endpointBytes s) (i + 1) count = some i := by
        simpa [search, a, b] using answer
      have := search_lower _ _ _ _ _ _ no
      omega
    · have no : search (slotData t) (request t) (endpointBytes t) (i + 1) count = some i := by
        simpa [search, a, b] using answer.symm
      have := search_lower _ _ _ _ _ _ no
      omega
    · simp [scanTrace, a, b, prefixEq, event, pin.pc]

theorem public_result {s t : Cpu} (pin : PublicEq s t) : resultAddress s = resultAddress t := by
  rw [resultAddress, resultAddress, pin.found, pin.tableAddress]

theorem public_trace {s t : Cpu} (pin : PublicEq s t) : fullTrace s = fullTrace t := by
  have core := scan_public pin 0 slotCount (by simp) pin.found
  have first : prepareTrace s = prepareTrace t := by
    simp only [prepareTrace, prologueTrace, prologueEvent, spillAddress,
      pin.pc, pin.stack, pin.contextAddress, event, readEvent]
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
    exact stable _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (offset_in entry.returnSlotValid inside)))))))
  have tableEq : table t = table s := by
    unfold table
    change other.readSize .q (context s) + BitVec.ofNat 64 sessionsOffset = _
    rw [stateWord]
  have used (i : Nat) (inside : i < slotCount) :
      (slotData t i).marker = (slotData s i).marker := by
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
  have sameUsed (i : Nat) (inside : i < slotCount) :
      occupied t.mem (slotAddress (table t) i) = occupied s.mem (slotAddress (table s) i) :=
    congrArg (· != 0#64) (used i inside)
  have matching (i : Nat) (inside : i < slotCount) :
      qualifies (request t) (endpointBytes t) (slotData t i) =
        qualifies (request s) (endpointBytes s) (slotData s i) := by
    rw [qualifies_eq, qualifies_eq, sameUsed i inside, testSame i inside false, testSame i inside true]
  have searchEq (i n : Nat) (fits : i + n ≤ slotCount) :
      search (slotData t) (request t) (endpointBytes t) i n =
      search (slotData s) (request s) (endpointBytes s) i n := by
    induction n generalizing i with
    | zero => exact Eq.refl (none : Option Nat)
    | succ n ih =>
      simp only [search, matching i (by omega), ih (i + 1) (by omega)]
  exact ⟨rfl, rfl, returnWord.symm, rfl, rfl, rfl, tableEq.symm, fun i hi => (sameUsed i hi).symm,
    fun i hi => (testSame i hi false).symm, (searchEq 0 slotCount (by simp)).symm⟩

end Discv5.SessionFind.X86_64
