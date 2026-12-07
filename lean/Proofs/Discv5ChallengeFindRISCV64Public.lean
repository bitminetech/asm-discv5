import Proofs.Discv5ChallengeFindRISCV64Run

namespace Discv5.ChallengeFind.RISCV64

open LeanRV64D
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

private theorem public_expired {p q : Placement} {s t : Machine} (pub : PublicEq p q s t)
    (i : Nat) (valid : i < slotCount) :
    expired (clock p s) (slotData p s i) = expired (clock q t) (slotData q t i) := by
  simp only [expired, pub.clock, pub.sent i valid]

private theorem public_test {p q : Placement} {s t : Machine} (pub : PublicEq p q s t)
    (i : Nat) (valid : i < slotCount) (ep : Bool) :
    fieldMatches p s i ep = fieldMatches q t i ep := by
  cases ep
  · exact pub.matchesID i valid
  · exact pub.matchesEndpoint i valid

private theorem public_current {p q : Placement} {s t : Machine} (pub : PublicEq p q s t)
    (i : Nat) (fit : i < slotCount) : currentSent p s i = currentSent q t i := by
  rw [currentSent, currentSent, public_expired pub i fit, pub.sent i fit]

private theorem public_hit {p q : Placement} {s t : Machine} (pub : PublicEq p q s t)
    (i : Nat) (fit : i < slotCount) : hit p s i = hit q t i := by
  simp only [hit, usable, matchBoth, pub.sent i fit, public_expired pub i fit, public_test pub i fit]

private theorem public_scan_result {p q : Placement} {s t : Machine} (pub : PublicEq p q s t)
    (count i : Nat) (fit : i + count ≤ slotCount) (spare : Spare) :
    scanResult p s count i spare = scanResult q t count i spare := by
  induction count generalizing i spare with
  | zero => simp only [scanResult, search, pub.fallback]
  | succ count ih =>
    have inside : i < slotCount := by omega
    rw [result_step, result_step, public_hit pub i inside, public_current pub i inside,
      public_expired pub i inside, ih (i+1) (by omega)]

theorem public_result {p q : Placement} {s t : Machine} (pub : PublicEq p q s t) :
    resultAddress p s = resultAddress q t := by
  have same : referenceResult p s = referenceResult q t :=
    public_scan_result pub slotCount 0 (by decide) none
  rw [resultAddress, resultAddress, same, pub.table]

private theorem public_round {p q : Placement} {s t : Machine} (pub : PublicEq p q s t)
    (base : Address) (i : Nat) (fit : i < slotCount) (spare : Spare) :
    roundTrace p s base i spare = roundTrace q t base i spare := by
  have sent (j : Nat) : sentAddress p s j = sentAddress q t j := by simp only [sentAddress, pub.table]
  have probe (ep : Bool) : probeFieldTrace p s base i ep = probeFieldTrace q t base i ep := by
    cases ep <;> simp only [probeFieldTrace, peer, pub.table, pub.needle, pub.endpoint]
  unfold roundTrace expiryTrace matchTrace usable matchBoth freeTrace occupiedTrace sentEvent
  cases spare with
  | none =>
    simp only [sent, pub.sent i fit, public_expired pub i fit, public_test pub i fit, probe]
  | some pair =>
    obtain ⟨j, old⟩ := pair
    simp only [sent, pub.sent i fit, public_expired pub i fit, public_test pub i fit, probe]

private theorem public_scan {p q : Placement} {s t : Machine} (pub : PublicEq p q s t)
    (base : Address) (count i : Nat) (fit : i + count ≤ slotCount) (spare : Spare) :
    scanTrace p s base count i spare = scanTrace q t base count i spare := by
  induction count generalizing i spare with
  | zero => simp only [scanTrace, choiceTrace, pub.fallback]
  | succ count ih =>
    have inside : i < slotCount := by omega
    rw [scanTrace, scanTrace, public_round pub base i inside, public_hit pub i inside,
      public_current pub i inside, ih (i+1) (by omega)]

theorem public_trace {p q : Placement} {s t : Machine} (pub : PublicEq p q s t)
    (base : Address) : fullTrace p s base = fullTrace q t base := by
  have core := public_scan pub base slotCount 0 (by decide) none
  have spill (i : Nat) : spillSlot s i = spillSlot t i := by
    change stackPointer s - 112#64 + BitVec.ofNat 64 (8 * i) =
      stackPointer t - 112#64 + BitVec.ofNat 64 (8 * i)
    rw [pub.stack]
  have savedEvents (n : Nat) (fit : n ≤ 13) : spillsTrace s base n fit = spillsTrace t base n fit := by
    induction n with
    | zero => rfl
    | succ n ih => simp only [spillsTrace, ih (by omega), spill]
  have first : prepareTrace s base = prepareTrace t base := by
    simp only [prepareTrace, inputTrace, clockTrace, savedEvents, pub.context, pub.clockAddress]
  have last : exitTrace s base = exitTrace t base := by
    simp only [exitTrace, restoreTrace, spill]
  simp only [fullTrace, first, core, last]

theorem peer_public {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (t : Machine) (stable : StableLoan p s t base)
    (stack : stackPointer s = stackPointer t) (back : link s = link t)
    (ctx : context s = context t) (query : needle s = needle t)
    (epAddr : endpoint s = endpoint t) (timeAddr : clockAddress s = clockAddress t)
    (fallback : any s = any t) : PublicEq p p s t := by
  have word : mappedBytes (view p t) (context t) 8 = mappedBytes (view p s) (context s) 8 := by
    rw [← ctx]
    exact mappedBytes_equal _ _ _ _ (fun i hi => stable.2 _ (.inr (.inl (.inl (.inl (context_span entry i hi))))))
  have tableEq : table p t = table p s := by
    unfold table statePointer
    rw [word]
  have now : clock p t = clock p s := by
    unfold clock
    rw [← timeAddr]
    exact mappedBytes_equal _ _ _ _ (fun i hi => stable.2 _ (.inr (.inl (.inl (.inr (clock_span entry i hi))))))
  have sent (i : Nat) (inside : i < slotCount) : (slotData p t i).sent = (slotData p s i).sent := by
    unfold slotData
    rw [tableEq]
    apply mappedBytes_equal
    intro j within
    exact stable.2 _ (.inr (.inl (.inr (.inl
      (table_span entry inside (off := 64) (width := 8) (by decide) j within)))))
  have test (i : Nat) (inside : i < slotCount) (ep : Bool) :
      fieldMatches p t i ep = fieldMatches p s i ep := by
    have field (j : Nat) (within : j < 32) : slotBytes p t i ep j = slotBytes p s i ep j := by
      have h := stable.2 _ (.inr (.inl (.inr (.inl (field_bytes entry inside ep within)))))
      cases ep <;> simpa only [slotBytes, Bool.false_eq_true, Bool.true_eq, if_false, if_true, slotData, tableEq] using h
    have input (j : Nat) (within : j < 32) : inputBytes p t ep j = inputBytes p s ep j := by
      have h := stable.2 _ (.inr (.inl (.inr (input_bytes entry ep within))))
      cases ep <;> simpa only [inputBytes, Bool.false_eq_true, Bool.true_eq, if_false, if_true, request,
        endpointBytes, ← query, ← epAddr] using h
    unfold fieldMatches fieldResult
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    change (Discv5.Reference.byteEqual (slotBytes p t i ep) (inputBytes p t ep) 32 = 1) ↔
      (Discv5.Reference.byteEqual (slotBytes p s i ep) (inputBytes p s ep) 32 = 1)
    rw [Discv5.Reference.byteEqual_eq_one_iff, Discv5.Reference.byteEqual_eq_one_iff]
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro within
    rw [field j within, input j within]
  exact ⟨stack, back, ctx, query, epAddr, tableEq.symm, timeAddr, now.symm, fallback,
    fun i inside => (sent i inside).symm,
    fun i inside => (test i inside false).symm, fun i inside => (test i inside true).symm⟩

end Discv5.ChallengeFind.RISCV64
