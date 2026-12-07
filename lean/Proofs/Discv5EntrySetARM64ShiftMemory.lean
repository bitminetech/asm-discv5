import Proofs.Discv5EntrySetARM64Frame

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (Within)

def slotBytes (s : State) (m : Memory) (i : Nat) : List (BitVec 8) :=
  Discv5.Copy.ARM64.readBytes m (slotRegion s i 0 slotSize).base slotSize

def shiftSlot (s : State) (m : Memory) (j : Nat) : Memory :=
  m.writeBytes (slotRegion s j 0 slotSize).base (slotBytes s m (j - 1))

theorem slot_bytes_length (s : State) (m : Memory) (i : Nat) :
    (slotBytes s m i).length = slotSize := Discv5.Copy.ARM64.readBytes_length _ _ _

theorem shift_frame {s : State} (entry : Entry s) {m : Memory} (frame : DataFrame s m)
    (j : Nat) (valid : j < capacity) : DataFrame s (shiftSlot s m j) := by
  apply frame.write
  intro a now
  rw [slot_bytes_length] at now
  exact .inr (slot_subset entry valid (by simp) now)

theorem shift_copies (s : State) (m : Memory) (i : Nat) :
    slotBytes s (shiftSlot s m i) i = slotBytes s m (i - 1) := by
  unfold slotBytes shiftSlot
  have length := Discv5.Copy.ARM64.readBytes_length m (slotRegion s (i - 1) 0 slotSize).base slotSize
  have copy := Discv5.Copy.ARM64.read_written m (slotRegion s i 0 slotSize).base
    (Discv5.Copy.ARM64.readBytes m (slotRegion s (i - 1) 0 slotSize).base slotSize)
    (by rw [length]; decide)
  rw [length] at copy
  exact copy

theorem shift_preserves {s : State} (entry : Entry s) (m : Memory) {i j : Nat}
    (first : i < capacity) (second : j < capacity) (other : i ≠ j) :
    slotBytes s (shiftSlot s m j) i = slotBytes s m i := by
  unfold shiftSlot slotBytes
  apply Discv5.Copy.ARM64.readBytes_outside
  intro a left right
  rw [Discv5.Copy.ARM64.readBytes_length] at right
  have leftValid := slot_valid entry first (by decide) (by simp : 0 + slotSize ≤ slotSize)
  have rightValid := slot_valid entry second (by decide) (by simp : 0 + slotSize ≤ slotSize)
  exact separate_slots entry first second other a (within_region _ leftValid left) (within_region _ rightValid right)

/-- At the k-th move, the source is still in its original position. Each move
copies the whole 96-byte slot, and the still-unvisited prefix is left intact. -/
def shiftTail (s : State) (n : Nat) : Nat → Memory → Memory
  | 0, m => m
  | k + 1, m => shiftTail s (n - 1) k (shiftSlot s m n)

theorem shiftTail_slots {s : State} (entry : Entry s) (n k : Nat)
    (valid : n < capacity) (moves : k ≤ n) (m : Memory) {i : Nat} (slot : i < capacity) :
    slotBytes s (shiftTail s n k m) i =
      if n - k < i ∧ i ≤ n then slotBytes s m (i - 1) else slotBytes s m i := by
  induction k generalizing n m i with
  | zero =>
    have impossible : ¬ (n - 0 < i ∧ i ≤ n) := by omega
    simp only [shiftTail, if_neg impossible]
  | succ k ih =>
    unfold shiftTail
    rw [ih (n - 1) (by omega) (by omega) _ slot]
    by_cases top : i = n
    · subst i
      have prev : ¬ ((n - 1) - k < n ∧ n ≤ n - 1) := by omega
      have moved : n - (k + 1) < n ∧ n ≤ n := by omega
      simp only [if_neg prev, if_pos moved, shift_copies]
    · by_cases range : n - (k + 1) < i ∧ i ≤ n
      · have below : (n - 1) - k < i ∧ i ≤ n - 1 := by omega
        simp only [if_pos range, if_pos below]
        exact shift_preserves entry m (by omega) valid (by omega)
      · have below : ¬ ((n - 1) - k < i ∧ i ≤ n - 1) := by omega
        simp only [if_neg range, if_neg below]
        exact shift_preserves entry m slot valid top

theorem shiftTail_frame {s : State} (entry : Entry s) {m : Memory} (frame : DataFrame s m)
    (n k : Nat) (valid : n < capacity) :
    DataFrame s (shiftTail s n k m) := by
  induction k generalizing n m with
  | zero => exact frame
  | succ k ih => exact ih (shift_frame entry frame n valid) (n - 1) (by omega)

end Discv5.EntrySet.ARM64
