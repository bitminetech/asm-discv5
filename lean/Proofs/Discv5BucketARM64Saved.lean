import Proofs.Discv5BucketARM64Prologue

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Zero.ARM64 (Within)

def slot (base : Address) (i : Nat) : Address := base + BitVec.ofNat 64 (8 * i)

private theorem disjoint_slots (base : Address) {i j : Nat} (different : i ≠ j) (first : i < 12) (second : j < 12) :
    ∀ k < 8, ¬Within (slot base j) 8 (slot base i + BitVec.ofNat 64 k) := by
  intro k hk hit
  obtain ⟨offset, within, eq⟩ := hit
  unfold slot at eq
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at eq
  have natEq := congrArg BitVec.toNat ((BitVec.add_right_inj base).mp eq)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8 * i + k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show 8 * j + offset < 2 ^ 64 by omega)] at natEq
  omega

theorem slot_second (base : Address) (k : Nat) : slot base (2 * k) + 8#64 = slot base (2 * k + 1) := by
  change base + BitVec.ofNat 64 (8 * (2 * k)) + BitVec.ofNat 64 8 =
    base + BitVec.ofNat 64 (8 * (2 * k + 1))
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, show 8 * (2 * k) + 8 = 8 * (2 * k + 1) by omega]

private theorem saved_pair_step (s : State) (n : Nat) :
    s.mem.writeBytes (stack s).base (savedBytes s (n + 1)) =
      (((s.mem.writeBytes (stack s).base (savedBytes s n)).write64
        (slot (stack s).base (2 * n)) (s.readReg64 (saveOrder n).1)).write64
        (slot (stack s).base (2 * n + 1)) (s.readReg64 (saveOrder n).2)) := by
  have append := append_word_pair s.mem (stack s).base (savedBytes s n)
    (s.readReg64 (saveOrder n).1) (s.readReg64 (saveOrder n).2)
  rw [saved_length, show 16 * n = 8 * (2 * n) by omega] at append
  change (((s.mem.writeBytes (stack s).base (savedBytes s n)).write64
    (slot (stack s).base (2 * n)) (s.readReg64 (saveOrder n).1)).write64
    (slot (stack s).base (2 * n) + 8#64) (s.readReg64 (saveOrder n).2)) = _ at append
  rw [slot_second] at append
  exact append.symm

theorem saved_pair (s : State) (n : Nat) (fit : n ≤ 6) {k : Nat} (inside : k < n) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s n)
    m.read64 (slot (stack s).base (2 * k)) = s.readReg64 (saveOrder k).1 ∧
    m.read64 (slot (stack s).base (2 * k + 1)) = s.readReg64 (saveOrder k).2 := by
  induction n with
  | zero => omega
  | succ n ih =>
    dsimp only
    rw [saved_pair_step]
    by_cases last : k = n
    · subst k
      refine ⟨?_, read64_write64 _ _ _⟩
      rw [read64_write64_disjoint _ _ _ _ (disjoint_slots _ (by omega) (by omega) (by omega)),
        read64_write64]
    · have ⟨a, b⟩ := ih (by omega) (by omega : k < n)
      constructor
      · rw [read64_write64_disjoint _ _ _ _ (disjoint_slots _ (by omega) (by omega) (by omega)),
          read64_write64_disjoint _ _ _ _ (disjoint_slots _ (by omega) (by omega) (by omega))]
        exact a
      · rw [read64_write64_disjoint _ _ _ _ (disjoint_slots _ (by omega) (by omega) (by omega)),
          read64_write64_disjoint _ _ _ _ (disjoint_slots _ (by omega) (by omega) (by omega))]
        exact b

theorem saved_readable {s : State} (entry : Entry s) (n : Nat) {k : Nat} (inside : k < 12) :
    (s.mem.writeBytes (stack s).base (savedBytes s n)).canRead (slot (stack s).base k) 8 = true := by
  apply write_bytes_preserves_read
  apply read_from_byte_grants
  intro i hi
  rw [slot, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact entry.stackRead (8 * k + i) (by omega)

end Discv5.Bucket.ARM64
