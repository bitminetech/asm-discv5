import Proofs.Discv5CopyARM64
import Proofs.Discv5ZeroARM64Memory

namespace Discv5.Copy.ARM64
open Arm64
open Discv5.Zero.ARM64 (allPerm_split)

private theorem next_offset (p : Addr) (i : Nat) :
    p + 1#64 + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (1 + i) := by
  rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]

theorem readBytes_length (m : Memory) (src : Addr) (n : Nat) : (readBytes m src n).length = n := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih => simp [readBytes, ih]

theorem readBytes_append (m : Memory) (src : Addr) (k n : Nat) :
    readBytes m src (k + n) = readBytes m src k ++ readBytes m (src + BitVec.ofNat 64 k) n := by
  induction k generalizing src with
  | zero => simp [readBytes]
  | succ k ih =>
    rw [show k + 1 + n = k + n + 1 by omega]
    simp only [readBytes, List.cons_append, List.cons.injEq, true_and]
    rw [ih, show (1 : Addr) = 1#64 from rfl, next_offset, Nat.add_comm 1 k]

theorem writeBytes_append (m : Memory) (dst : Addr) (front rest : List (BitVec 8)) :
    m.writeBytes dst (front ++ rest) = (m.writeBytes dst front).writeBytes (dst + BitVec.ofNat 64 front.length) rest := by
  induction front generalizing m dst with
  | nil => simp [Memory.writeBytes]
  | cons b front ih =>
    simp only [List.cons_append, Memory.writeBytes, List.length_cons]
    rw [ih, next_offset, Nat.add_comm 1 front.length]

theorem writeBytes_outside (m : Memory) (p a : Addr) (bytes : List (BitVec 8))
    (outside : ¬ Within p bytes.length a) : (m.writeBytes p bytes).cells a = m.cells a := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b rest ih =>
    have first : a ≠ p := by
      intro same
      exact outside ⟨0, by simp, by simpa using same⟩
    have tail : ¬ Within (p + 1) rest.length a := by
      intro hit
      apply outside
      simpa only [List.length_cons, Nat.add_comm 1 rest.length] using Discv5.Zero.ARM64.Within.suffix (m := 1) hit
    simp only [Memory.writeBytes]
    rw [ih (m.write8 p b) (p + 1#64) tail]
    simp [Memory.write8, first]

theorem writeBytes_perm (m : Memory) (p a : Addr) (bytes : List (BitVec 8)) :
    (m.writeBytes p bytes).perm a = m.perm a := by
  induction bytes generalizing m p with
  | nil => rfl
  | cons b rest ih =>
    simp only [Memory.writeBytes, ih, Discv5.StoreBE.ARM64.write8_perm]

theorem writeBytes_allPerm (m : Memory) (p a : Addr) (bytes : List (BitVec 8))
    (test : Option Perm → Bool) (width : Nat) :
    (m.writeBytes p bytes).allPerm test a width = m.allPerm test a width := by
  induction width generalizing a with
  | zero => rfl
  | succ width ih => simp only [Memory.allPerm, writeBytes_perm, ih]

theorem readBytes_outside (m : Memory) (p src : Addr) (bytes : List (BitVec 8)) (n : Nat)
    (apart : ∀ a, Within src n a → ¬ Within p bytes.length a) :
    readBytes (m.writeBytes p bytes) src n = readBytes m src n := by
  induction n generalizing src with
  | zero => rfl
  | succ n ih =>
    have front : ¬ Within p bytes.length src := apart _ ⟨0, by omega, by simp⟩
    have rest : ∀ a, Within (src + 1) n a → ¬ Within p bytes.length a := by
      intro a hit
      apply apart
      simpa only [Nat.add_comm 1 n] using Discv5.Zero.ARM64.Within.suffix (m := 1) hit
    simp only [readBytes]
    rw [ih _ rest]
    unfold Memory.read8
    rw [writeBytes_outside _ _ _ _ front]

theorem writeBytes_image {m : Memory} {base dst : Addr} (bytes : List (BitVec 8))
    (image : ImageLoaded base m) (apart : ∀ a, Within base 48 a → ¬ Within dst bytes.length a) :
    ImageLoaded base (m.writeBytes dst bytes) := by
  intro i
  obtain ⟨aligned, executable, encoded⟩ := image i
  refine ⟨aligned, ?_, ?_⟩
  · unfold Memory.canExec
    rwa [writeBytes_allPerm]
  · have cell (j : Nat) (hj : j < 4) :
        (m.writeBytes dst bytes).cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j) =
          m.cells (base + BitVec.ofNat 64 (4 * i.val) + BitVec.ofNat 64 j) := by
      apply writeBytes_outside
      apply apart
      exact ⟨4 * i.val + j, by have hi := i.isLt; omega, by rw [BitVec.ofNat_add, BitVec.add_assoc]⟩
    simp only [Memory.read32, Memory.read8] at encoded ⊢
    rw [cell 0 (by decide), cell 1 (by decide), cell 2 (by decide), cell 3 (by decide)]
    exact encoded

theorem copy_word (m : Memory) (dst src : Addr) :
    m.write64 dst (m.read64 src) = m.writeBytes dst (readBytes m src 8) := by
  simp only [Memory.write64, Memory.read64, Memory.writeBytes, readBytes, BitVec.extractLsb'_append_eq_ite]
  simp [BitVec.add_assoc]

theorem noLazy_split (m : Memory) (a : Addr) (p n : Nat) :
    m.allNoLazyFree a (p + n) = (m.allNoLazyFree a p && m.allNoLazyFree (a + BitVec.ofNat 64 p) n) := by
  induction p generalizing a with
  | zero => simp [Memory.allNoLazyFree]
  | succ p ih =>
    rw [show p + 1 + n = p + n + 1 by omega]
    simp only [Memory.allNoLazyFree, ih, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 p,
      Bool.and_assoc]

theorem canRead_split (m : Memory) (a : Addr) (p n : Nat) :
    m.canRead a (p + n) = (m.canRead a p && m.canRead (a + BitVec.ofNat 64 p) n) := by
  unfold Memory.canRead
  rw [allPerm_split, noLazy_split]
  simp only [Bool.and_assoc, Bool.and_left_comm]

theorem writeBytes_readable (m : Memory) (p src : Addr) (bytes : List (BitVec 8)) (n : Nat)
    (apart : ∀ a, Within src n a → ¬ Within p bytes.length a) :
    (m.writeBytes p bytes).canRead src n = m.canRead src n := by
  unfold Memory.canRead
  rw [writeBytes_allPerm]
  congr 1
  induction n generalizing src with
  | zero => rfl
  | succ n ih =>
    have front : ¬ Within p bytes.length src := apart _ ⟨0, by omega, by simp⟩
    have rest : ∀ a, Within (src + 1#64) n a → ¬ Within p bytes.length a := by
      intro a hit
      apply apart
      simpa only [Nat.add_comm 1 n] using Discv5.Zero.ARM64.Within.suffix (m := 1) hit
    simp only [Memory.allNoLazyFree, ih _ rest, Memory.isLazyFree, writeBytes_outside _ _ _ _ front]

theorem read_written (m : Memory) (dst : Addr) (bytes : List (BitVec 8))
    (valid : bytes.length ≤ 2 ^ 64) :
    readBytes (m.writeBytes dst bytes) dst bytes.length = bytes := by
  induction bytes generalizing m dst with
  | nil => rfl
  | cons b rest ih =>
    have apart : ¬ Within (dst + 1#64) rest.length dst := by
      rintro ⟨i, hi, equal⟩
      rw [next_offset] at equal
      have eq : (0#64) = BitVec.ofNat 64 (1 + i) :=
        (BitVec.add_right_inj dst).mp (by simpa only [BitVec.add_zero] using equal)
      have natural := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat] at natural
      simp only [List.length_cons] at valid
      rw [Nat.mod_eq_of_lt (by omega)] at natural
      omega
    have first := writeBytes_outside (m.write8 dst b) (dst + 1#64) dst rest apart
    have head : ((m.write8 dst b).writeBytes (dst + 1#64) rest).read8 dst = b := by
      unfold Memory.read8
      rw [first]
      simp [Memory.write8]
    have tail := ih (m.write8 dst b) (dst + 1#64) (by simp only [List.length_cons] at valid; omega)
    change ((m.write8 dst b).writeBytes (dst + 1#64) rest).read8 dst ::
      readBytes ((m.write8 dst b).writeBytes (dst + 1#64) rest) (dst + 1#64) rest.length = b :: rest
    rw [head, tail]

end Discv5.Copy.ARM64
