import Requirements.Discv5CandidateFindRISCV64
import Proofs.Discv5CandidateFindRISCV64Run
import Proofs.Discv5CandidateFindRISCV64Deterministic

namespace Discv5.CandidateFind.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.Reference.CandidateFind hiding slotAddress

theorem post {p : Placement} {s t : Machine} {base : Address} {trace : List Event}
    (callee : CheckedCompare) (entry : Entry p s base) (complete : Completed base s t trace) :
    trace = wholeTrace p s base ∧ ABIFrame s t ∧ OutsideSpill p s t ∧ Returned p s t := by
  obtain ⟨u, run, frame, returned, stack, saved, value⟩ := run_call callee entry
  obtain ⟨sameTrace, sameState⟩ := (Replay.match_prefix entry run returned complete.1).2 complete.2
  cases sameState
  exact ⟨sameTrace, ⟨returned, stack, saved, frame.stable.1⟩, frame.outside, value⟩

theorem probe_length (p : Placement) (s : Machine) (base : Address) (i : Nat) :
    (probeTrace p s base i).length = 303 := by
  unfold probeTrace probeSetupTrace childTrace
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_map,
    Discv5.Model.ByteEqual.RISCV64.callTrace_length]
  split <;> rfl

theorem scan_bound (p : Placement) (s : Machine) (base : Address) (i fuel : Nat) :
    (scanTrace p s base i fuel).length ≤ fuel * 305 + 3 := by
  induction fuel generalizing i with
  | zero => simp [scanTrace, guardTrace]
  | succ fuel ih =>
    have prefixLength : (guardTrace s base).length = 2 := rfl
    by_cases matched : idMatches (request p s) (slotData p s) i = true
    · simp only [scanTrace, matched, if_true, List.length_append, prefixLength, probe_length, List.length_nil]
      omega
    · have rest := ih (i + 1)
      simp only [scanTrace, if_neg matched, List.length_append, prefixLength, probe_length]
      omega

theorem whole_bound {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (wholeTrace p s base).length ≤ bound := by
  have pre : (prepareTrace s base).length = 17 := rfl
  have endLength : (exitTrace s base).length = 15 := rfl
  have middle := scan_bound p s base 0 (count p s)
  have count := entry.countLimit
  simp only [wholeTrace, List.length_append, pre, endLength, bound]
  omega

theorem match_public {p q : Placement} {s t : Machine} (pub : PublicEq p q s t) {i : Nat}
    (inside : i < count p s) :
    idMatches (request p s) (slotData p s) i = idMatches (request q t) (slotData q t) i := by
  apply Bool.eq_iff_iff.mpr
  simp only [idMatches, beq_iff_eq, identifierSize]
  change (Discv5.Reference.byteEqual (slotData p s i) (request p s) 32 = 1) ↔
    (Discv5.Reference.byteEqual (slotData q t i) (request q t) 32 = 1)
  rw [Discv5.Reference.byteEqual_eq_one_iff, Discv5.Reference.byteEqual_eq_one_iff]
  apply forall_congr'
  intro k
  constructor <;> intro equal within
  · rw [← pub.2.2.2.2.2.1 k within, ← pub.2.2.2.2.2.2 i inside k within]
    exact equal within
  · rw [pub.2.2.2.2.2.1 k within, pub.2.2.2.2.2.2 i inside k within]
    exact equal within

theorem result_public {p q : Placement} {s t : Machine} (pub : PublicEq p q s t) :
    result (lookup s) (request p s) (slotData p s) (count p s) =
      result (lookup t) (request q t) (slotData q t) (count q t) := by
  have findCongr : ∀ xs : List Nat, (∀ i ∈ xs, i < count p s) →
      xs.find? (idMatches (request p s) (slotData p s)) =
        xs.find? (idMatches (request q t) (slotData q t)) := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      intro bounded
      simp only [List.find?_cons, match_public pub (bounded i (by simp))]
      rw [ih (fun k h => bounded k (by simp [h]))]
  unfold result find
  rw [← pub.2.2.2.1, pub.2.1]
  rw [findCongr _ (fun i h => List.mem_range.mp h)]

theorem trace_public {p q : Placement} {s t : Machine} (pub : PublicEq p q s t) (base : Address) :
    wholeTrace p s base = wholeTrace q t base := by
  have sameSP := pub.1
  have sameLookup := pub.2.1
  have sameNeedle := pub.2.2.1
  have sameCount := pub.2.2.2.1
  have guard : guardTrace s base = guardTrace t base := by simp [guardTrace, countAddress, sameLookup]
  have scan : ∀ i n, i + n ≤ count p s → scanTrace p s base i n = scanTrace q t base i n := by
    intro i n limited
    induction n generalizing i with
    | zero => simp [scanTrace, guard]
    | succ n ih =>
      have test := match_public pub (i := i) (by omega)
      have probe : probeTrace p s base i = probeTrace q t base i := by
        simp only [probeTrace, childTrace, sameLookup, sameNeedle, test]
      simp only [scanTrace, guard, probe, test, ih (i + 1) (by omega)]
  have slot (n : Nat) : slotAddress s n = slotAddress t n := by
    simp [slotAddress, stack, sameSP]
  have spills (n : Nat) : spillTrace s base n = spillTrace t base n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold spillTrace
      split <;> simp only [ih, slot]
  have head : prepareTrace s base = prepareTrace t base := by simp [prepareTrace, spills]
  have tail : exitTrace s base = exitTrace t base := by
    unfold exitTrace restoreTrace
    simp only [slot]
  unfold wholeTrace
  rw [head, tail, scan 0 (count p s) (by omega), sameCount]

end Discv5.CandidateFind.RISCV64
