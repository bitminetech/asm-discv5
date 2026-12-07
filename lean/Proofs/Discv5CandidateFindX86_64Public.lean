import Proofs.Discv5CandidateFindX86_64Boundary

namespace Discv5.CandidateFind.X86_64

open X86 Discv5.Baseline Discv5.Reference.CandidateFind

theorem match_public {a b : Cpu} (pub : PublicEq a b) {i : Nat} (inside : i < count a) :
    idMatches (request a) (slotData a) i = idMatches (request b) (slotData b) i := by
  apply Bool.eq_iff_iff.mpr
  simp only [idMatches, beq_iff_eq, identifierSize]
  change (Discv5.Reference.byteEqual (slotData a i) (request a) 32 = 1) ↔
    (Discv5.Reference.byteEqual (slotData b i) (request b) 32 = 1)
  rw [Discv5.Reference.byteEqual_eq_one_iff, Discv5.Reference.byteEqual_eq_one_iff]
  apply forall_congr'
  intro k
  constructor <;> intro equal within
  · rw [← pub.2.2.2.2.2.2.1 k within, ← pub.2.2.2.2.2.2.2 i inside k within]
    exact equal within
  · rw [pub.2.2.2.2.2.2.1 k within, pub.2.2.2.2.2.2.2 i inside k within]
    exact equal within

theorem result_public {a b : Cpu} (pub : PublicEq a b) :
    result (lookup a) (request a) (slotData a) (count a) =
      result (lookup b) (request b) (slotData b) (count b) := by
  have findCongr : ∀ xs : List Nat, (∀ i ∈ xs, i < count a) →
      xs.find? (idMatches (request a) (slotData a)) =
        xs.find? (idMatches (request b) (slotData b)) := by
    intro xs
    induction xs with
    | nil => simp
    | cons i xs ih =>
      intro bounded
      simp only [List.find?_cons, match_public pub (bounded i (by simp))]
      rw [ih (fun k h => bounded k (by simp [h]))]
  unfold result find
  rw [← pub.2.2.2.2.2.1, pub.2.2.2.1]
  rw [findCongr _ (fun i h => List.mem_range.mp h)]

theorem trace_public {a b : Cpu} (pub : PublicEq a b) : wholeTrace a = wholeTrace b := by
  have samePC := pub.1
  have sameSP := pub.2.1
  have sameSpills (n : Nat) : Discv5.Bucket.X86_64.spillAddress a n = Discv5.Bucket.X86_64.spillAddress b n := by
    simp [Discv5.Bucket.X86_64.spillAddress, sameSP]
  have sameLookup := pub.2.2.2.1
  have sameNeedle := pub.2.2.2.2.1
  have sameCount := pub.2.2.2.2.2.1
  have guard : guardTrace a = guardTrace b := by simp [guardTrace, countAddress, samePC, sameLookup]
  have scan : ∀ i n, i + n ≤ count a → scanTrace a i n = scanTrace b i n := by
    intro i n limited
    induction n generalizing i with
    | zero => simp [scanTrace, guard, samePC]
    | succ n ih =>
      have test := match_public pub (i := i) (by omega)
      have probe : probeTrace a i = probeTrace b i := by
        simp only [probeTrace, samePC, sameLookup, sameNeedle, test, sameSpills]
      simp only [scanTrace, guard, probe, test, ih (i + 1) (by omega)]
  have head : prepareTrace a = prepareTrace b := by
    simp [prepareTrace, prologueTrace, prologueEvent, samePC, sameSpills]
  have tail : finishTrace a = finishTrace b := by
    simp [finishTrace, popTrace, popEvent, samePC, sameSP, sameSpills]
  unfold wholeTrace
  rw [head, tail, scan 0 (count a) (by omega), sameCount]

end Discv5.CandidateFind.X86_64
