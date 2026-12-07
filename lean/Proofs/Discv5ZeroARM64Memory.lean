import Models.Discv5ZeroARM64
import Proofs.Discv5StoreBEARM64Contract

namespace Discv5.Zero.ARM64

open Arm64

theorem Within.prefix {a p : Addr} {m n : Nat}
    (hit : Within p m a) (le : m ≤ n) : Within p n a := by
  obtain ⟨i, hi, rfl⟩ := hit
  exact ⟨i, Nat.lt_of_lt_of_le hi le, rfl⟩

theorem Within.suffix {a p : Addr} {m n : Nat}
    (hit : Within (p + BitVec.ofNat 64 m) n a) : Within p (m + n) a := by
  obtain ⟨i, hi, rfl⟩ := hit
  exact ⟨m + i, by omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩

theorem Within.split {a p : Addr} {m n : Nat} (hit : Within p (m + n) a) :
    Within p m a ∨ Within (p + BitVec.ofNat 64 m) n a := by
  obtain ⟨i, hi, rfl⟩ := hit
  by_cases before : i < m
  · exact .inl ⟨i, before, rfl⟩
  · refine .inr ⟨i - m, by omega, ?_⟩
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show m + (i - m) = i by omega]

theorem fill_split (m : Memory) (dst : Addr) (p n : Nat) :
    fill m dst (p + n) = fill (fill m dst p) (dst + BitVec.ofNat 64 p) n := by
  induction p generalizing m dst with
  | zero => simp [fill, Memory.writeBytes]
  | succ p ih =>
    rw [show p + 1 + n = p + n + 1 by omega]
    simp only [fill, List.replicate_succ, Memory.writeBytes]
    change fill (m.write8 dst 0) (dst + 1) (p + n) =
      fill (fill (m.write8 dst 0) (dst + 1) p) (dst + BitVec.ofNat 64 (p + 1)) n
    rw [ih, BitVec.add_assoc, BitVec.ofNat_add, BitVec.add_comm (BitVec.ofNat 64 p)]
    rfl

theorem fill_outside (m : Memory) (p a : Addr) {n : Nat}
    (outside : ¬ Within p n a) : (fill m p n).cells a = m.cells a := by
  induction n generalizing m p with
  | zero => rfl
  | succ n ih =>
    have first : a ≠ p := by
      intro same
      exact outside ⟨0, by omega, by simpa using same⟩
    have rest : ¬ Within (p + 1) n a := by
      intro hit
      exact outside (by simpa only [Nat.add_comm 1 n] using Within.suffix (m := 1) hit)
    change (fill (m.write8 p 0) (p + 1) n).cells a = m.cells a
    rw [ih _ _ rest]
    simp [Memory.write8, first]

theorem fill_zero (m : Memory) (p a : Addr) {n : Nat}
    (inside : Within p n a) : (fill m p n).read8 a = 0 := by
  induction n generalizing m p with
  | zero => obtain ⟨_, impossible, _⟩ := inside; omega
  | succ n ih =>
    change (fill (m.write8 p 0) (p + 1) n).read8 a = _
    by_cases rest : Within (p + 1) n a
    · exact ih _ _ rest
    · unfold Memory.read8
      rw [fill_outside _ _ _ rest]
      obtain first | tail := Within.split (m := 1) (n := n)
        (by simpa only [Nat.add_comm 1 n] using inside)
      · obtain ⟨i, hi, eq⟩ := first
        have zero : i = 0 := by omega
        subst i
        simp [Memory.write8, eq]
      · exact False.elim (rest tail)

theorem fill_perm (m : Memory) (p a : Addr) (n : Nat) :
    (fill m p n).perm a = m.perm a := by
  induction n generalizing m p with
  | zero => rfl
  | succ n ih =>
    change (fill (m.write8 p 0) (p + 1) n).perm a = _
    rw [ih, Discv5.StoreBE.ARM64.write8_perm]

theorem fill_allPerm (m : Memory) (p a : Addr) (n : Nat) (test : Option Perm → Bool) (width : Nat) :
    (fill m p n).allPerm test a width = m.allPerm test a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih => simp only [Memory.allPerm, fill_perm, ih]

theorem allPerm_split (m : Memory) (a : Addr) (test : Option Perm → Bool) (p n : Nat) :
    m.allPerm test a (p + n) = (m.allPerm test a p && m.allPerm test (a + BitVec.ofNat 64 p) n) := by
  induction p generalizing a with
  | zero => simp [Memory.allPerm]
  | succ p ih =>
    rw [show p + 1 + n = p + n + 1 by omega]
    simp only [Memory.allPerm, ih, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 p,
      Bool.and_assoc]

theorem fill_writable {m : Memory} {p : Addr} {width remaining : Nat}
    (grant : m.canWrite p (width + remaining) = true) :
    m.canWrite p width = true ∧
      (fill m p width).canWrite (p + BitVec.ofNat 64 width) remaining = true := by
  unfold Memory.canWrite at grant ⊢
  rw [allPerm_split] at grant
  rw [fill_allPerm]
  exact Bool.and_eq_true_iff.mp grant

theorem fill_image {m : Memory} {base dst : Addr} {n : Nat}
    (image : ImageLoaded base m) (separate : Away base dst n) :
    ImageLoaded base (fill m dst n) := by
  intro i
  obtain ⟨aligned, executable, encoded⟩ := image i
  refine ⟨aligned, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [fill_allPerm]
  · have cell (j : Nat) (hj : j < 4) :
        (fill m dst n).cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j) =
          m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j) := by
      apply fill_outside
      apply separate
      exact ⟨4 * i.val + j, by have hi := i.isLt; omega, by
        rw [BitVec.ofNat_add, BitVec.add_assoc]⟩
    simp only [Memory.read32, Memory.read8] at encoded ⊢
    rw [cell 0 (by decide), cell 1 (by decide), cell 2 (by decide), cell 3 (by decide)]
    exact encoded

end Discv5.Zero.ARM64
