import Proofs.Discv5SessionPutARM64FindPublic
namespace Discv5.SessionPut.ARM64
open Arm64 Discv5.Baseline Discv5.SessionFind Discv5.SessionFind.ARM64

structure RawFindPublicEq (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : (stack s).base = (stack t).base
  link : returnPC s = returnPC t
  contextAddress : context s = context t
  identifierAddress : needle s = needle t
  endpointAddress : endpoint s = endpoint t
  tableAddress : table s = table t
  request : ∀ i < 32, ARM64.request s i = ARM64.request t i
  endpoint : ∀ i < 32, endpointBytes s i = endpointBytes t i
  markers : ∀ j < 256, (slotData s j).marker = (slotData t j).marker
  identifier : ∀ j < 256, (slotData s j).marker ≠ 0#64 → ∀ i < 32,
    (slotData s j).identifier i = (slotData t j).identifier i
  recordEndpoint : ∀ j < 256, (slotData s j).marker ≠ 0#64 → ∀ i < 32,
    (slotData s j).endpoint i = (slotData t j).endpoint i

theorem raw_find_public_eq {s t : State} (raw : RawFindPublicEq s t) : FindPublicEq s t := by
  have used (i : Nat) (inside : i < slotCount) :
      occupied s.mem (slotAddress (table s) i) = occupied t.mem (slotAddress (table t) i) := by
    change ((slotData s i).marker != 0#64) = ((slotData t i).marker != 0#64)
    rw [raw.markers i inside]
  have activeMarker (i : Nat) (active : occupied s.mem (slotAddress (table s) i) = true) :
      (slotData s i).marker ≠ 0#64 := by
    change ((slotData s i).marker != 0#64) = true at active
    exact bne_iff_ne.mp active
  have testSame (i : Nat) (inside : i < slotCount) (active : occupied s.mem (slotAddress (table s) i) = true) (ep : Bool) :
      fieldMatches s i ep = fieldMatches t i ep := by
    have slotEq (j : Nat) (within : j < 32) : slotBytes s i ep j = slotBytes t i ep j := by
      cases ep
      · exact raw.identifier i inside (activeMarker i active) j within
      · exact raw.recordEndpoint i inside (activeMarker i active) j within
    have inputEq (j : Nat) (within : j < 32) : inputBytes s ep j = inputBytes t ep j := by
      cases ep
      · exact raw.request j within
      · exact raw.endpoint j within
    unfold fieldMatches fieldResult
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    change (Discv5.Reference.byteEqual (slotBytes s i ep) (inputBytes s ep) 32 = 1) ↔
      (Discv5.Reference.byteEqual (slotBytes t i ep) (inputBytes t ep) 32 = 1)
    rw [Discv5.Reference.byteEqual_eq_one_iff, Discv5.Reference.byteEqual_eq_one_iff]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro within
    rw [slotEq j within, inputEq j within]
  have matching (i : Nat) (inside : i < slotCount) :
      qualifies (ARM64.request s) (endpointBytes s) (slotData s i) =
      qualifies (ARM64.request t) (endpointBytes t) (slotData t i) := by
    rw [qualifies_eq, qualifies_eq, ← used i inside]
    by_cases active : occupied s.mem (slotAddress (table s) i) = true
    · rw [testSame i inside active false, testSame i inside active true]
    · have inactive : occupied s.mem (slotAddress (table s) i) = false := by
        cases h : occupied s.mem (slotAddress (table s) i) <;> simp_all
      simp [inactive]
  have searchEq (i n : Nat) (fits : i+n ≤ slotCount) :
      search (slotData s) (ARM64.request s) (endpointBytes s) i n =
      search (slotData t) (ARM64.request t) (endpointBytes t) i n := by
    induction n generalizing i with
    | zero => rfl
    | succ n ih => simp only [search, matching i (by omega), ih (i+1) (by omega)]
  refine ⟨raw.pc,raw.stack,raw.link,raw.contextAddress,raw.identifierAddress,raw.endpointAddress,raw.tableAddress,used,?_,?_⟩
  · intro i hi active
    exact testSame i hi active false
  · exact searchEq 0 slotCount (by simp)
end Discv5.SessionPut.ARM64
