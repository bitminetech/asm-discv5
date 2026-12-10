import Requirements.Discv5SessionPutRISCV64Boundary

namespace Discv5.SessionPut.RISCV64

open Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.SessionFind (slotCount qualifies search reference)
open Discv5.SessionFind.RISCV64 (slotData request endpointBytes)

theorem search_eq_of_matches {left right : Nat → Discv5.SessionFind.Slot}
    {ln le rn re : Nat → BitVec 8} {i n : Nat} (fits : i + n ≤ slotCount)
    (matching : ∀ j < slotCount, qualifies ln le (left j) = qualifies rn re (right j)) :
    search left ln le i n = search right rn re i n := by
  induction n generalizing i with
  | zero => simp only [search]
  | succ n ih => simp only [search, matching i (by omega), ih (i := i + 1) (by omega)]

theorem compare_word_eq {a b c d : Nat → BitVec 8} (key : ∀ j < 32, a j = c j)
    (record : ∀ j < 32, b j = d j) :
    (Discv5.Reference.byteEqual a b 32 == 1#64) = (Discv5.Reference.byteEqual c d 32 == 1#64) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  change (Discv5.Reference.byteEqual a b 32 = 1) ↔ (Discv5.Reference.byteEqual c d 32 = 1)
  rw [Discv5.Reference.byteEqual_eq_one_iff, Discv5.Reference.byteEqual_eq_one_iff]
  apply forall_congr'
  intro j
  apply imp_congr_right
  intro fit
  rw [key j fit, record j fit]

theorem qualifying_eq {p q : Placement} {s u : Machine} (pub : PublicEq p q s u) :
    ∀ j < slotCount, qualifies (request p s) (endpointBytes p s) (slotData p s j) =
      qualifies (request q u) (endpointBytes q u) (slotData q u j) := by
  intro j fits
  have marker := pub.markers j fits
  by_cases empty : (slotData p s j).marker = 0#64
  · have also : (slotData q u j).marker = 0#64 := marker.symm.trans empty
    simp only [qualifies, empty, also, show (0#64 != 0) = false from rfl, Bool.false_and]
  · have id := compare_word_eq (pub.identifier j fits empty) pub.request
    have ep := compare_word_eq (pub.recordEndpoint j fits empty) pub.endpointBytes
    simp only [qualifies, Discv5.SessionFind.identifierSize, Discv5.SessionFind.endpointSize, marker, id, ep]

theorem public_reference {p q : Placement} {s u : Machine} (pub : PublicEq p q s u) :
    reference (slotData p s) (request p s) (endpointBytes p s) =
      reference (slotData q u) (request q u) (endpointBytes q u) :=
  search_eq_of_matches (i := 0) (n := slotCount) (by omega) (qualifying_eq pub)

private theorem chosen_eq {left right : Nat → Discv5.SessionFind.Slot}
    (marks : ∀ i < slotCount, (left i).marker = (right i).marker)
    (n i best : Nat) (bound : i + n ≤ slotCount) (validBest : best < slotCount) :
    chooseFreeOrOldest left n i best = chooseFreeOrOldest right n i best := by
  induction n generalizing i best with
  | zero => rfl
  | succ n ih =>
    have hi : i < slotCount := by omega
    simp only [chooseFreeOrOldest, marks i hi, marks best validBest]
    split
    · rfl
    · exact ih (i + 1) _ (by omega) (by split <;> assumption)

theorem public_selection {p q : Placement} {s u : Machine} (pub : PublicEq p q s u) :
    SelectedAddress p s = SelectedAddress q u := by
  unfold SelectedAddress selected
  rw [public_reference pub, chosen_eq pub.markers slotCount 0 0 (by omega) (by decide), pub.table]

end Discv5.SessionPut.RISCV64
