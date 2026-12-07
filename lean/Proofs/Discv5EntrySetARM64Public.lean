import Proofs.Discv5EntrySetARM64Run

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (setupTrace saveTrace)

private theorem scan_congr (key : List UInt8) (a b : List Discv5.EntrySet.Entry)
    (same : a.map Discv5.EntrySet.Entry.key = b.map Discv5.EntrySet.Entry.key) :
    scan key a = scan key b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [scan]
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at same
      simp only [scan, same.1, ih ys same.2]

theorem same_public_outcome {s u : State} (samePublic : SamePublic s u) :
    count s = count u ∧ chosen s = chosen u ∧
      decideUpdate (oldEntries s) (input s).key = decideUpdate (oldEntries u) (input u).key := by
  obtain ⟨_, _, _, _, _, _, key, keys⟩ := samePublic
  have occupancy : count s = count u := by
    have n := congrArg List.length keys
    simpa only [List.length_map, show (oldEntries s).length = count s from entries_count _ _ _,
      show (oldEntries u).length = count u from entries_count _ _ _] using n
  have step : scan (input s).key (oldEntries s) = scan (input u).key (oldEntries u) := by
    rw [key]
    exact scan_congr _ _ _ keys
  have chosenEq : chosen s = chosen u := by
    unfold chosen
    rw [← scan_index, ← scan_index, step]
  have matchedEq : matched s = matched u := congrArg Prod.snd step
  exact ⟨occupancy, chosenEq, by rw [outcome_native, outcome_native, matchedEq, chosenEq, occupancy]⟩

theorem same_public_retirement {s u : State} (samePublic : SamePublic s u) :
    bodyRetirement s (decideUpdate (oldEntries s) (input s).key) ++
        finalRetirement s (decideUpdate (oldEntries s) (input s).key) =
      bodyRetirement u (decideUpdate (oldEntries u) (input u).key) ++
        finalRetirement u (decideUpdate (oldEntries u) (input u).key) := by
  obtain ⟨occupancy, index, outcome⟩ := same_public_outcome samePublic
  obtain ⟨pc, sp, _, base, keyLoanEq, valueLoanEq, key, keys⟩ := samePublic
  have marks : marked s = marked u := by funext i; simp only [marked, pc]
  have frame : stack s = stack u := by simp only [stack, sp]
  have cell : countAddress s = countAddress u := by simp only [countAddress, base]
  have addresses (i : Nat) : slotAddress s i = slotAddress u i := by
    simp only [slotAddress, tableAddress, base]
  have keySize : keyLength s = keyLength u := congrArg Region.size keyLoanEq
  have valueSize : valueLength s = valueLength u := congrArg Region.size valueLoanEq
  have compare (a b : Address) (x y : List UInt8) (i n : Nat) :
      keyRetirement s a b x y i n = keyRetirement u a b x y i n := by
    induction n generalizing i with
    | zero => simp only [keyRetirement, marks]
    | succ n ih => simp only [keyRetirement, pc, marks, ih]
  have search (k : List UInt8) (ks : List (List UInt8)) (i : Nat) :
      tableRetirement s k i ks = tableRetirement u k i ks := by
    induction ks generalizing i with
    | nil => simp only [tableRetirement, marks]
    | cons head tail ih =>
      simp only [tableRetirement, marks, pc, addresses, keyLoanEq, compare, ih]
  have shifts (top n : Nat) : shiftRetirement s top n = shiftRetirement u top n := by
    induction n generalizing top with
    | zero => simp only [shiftRetirement, marks]
    | succ n ih => simp only [shiftRetirement, marks, pc, slot_region_base, addresses, ih]
  have saves : setupTrace s = setupTrace u := by
    simp [setupTrace, saveTrace, pc, Discv5.Bucket.ARM64.stack, sp]
  have restore (n : Nat) : restoreTrace s n = restoreTrace u n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [restoreTrace, restoreEvent, ih, pc, frame]
  have scanning : scanRetirement s = scanRetirement u := by
    simp only [scanRetirement, prepareTrace, saves, marks, pc, cell, key, keys, search]
  rw [outcome]
  cases decideUpdate (oldEntries u) (input u).key <;>
    simp only [bodyRetirement, scanning, finalRetirement, finishTrace, marks, restore, pc, frame,
      occupancy, index, placeRetirement, installTrace, addresses, keyLoanEq, valueLoanEq, keySize, valueSize,
      reserveRetirement, shifts, cell]

end Discv5.EntrySet.ARM64
