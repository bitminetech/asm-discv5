import Proofs.Discv5CopyARM64Memory
import Proofs.Baseline

namespace Discv5.Bucket.ARM64

open Arm64 Discv5.Baseline
open Discv5.Copy.ARM64 (readBytes writeBytes_append writeBytes_outside readBytes_outside read_written canRead_split)
open Discv5.Zero.ARM64 (Within)

def wordBytes (x : Address) : List (BitVec 8) :=
  [x.extractLsb' 0 8, x.extractLsb' 8 8, x.extractLsb' 16 8, x.extractLsb' 24 8,
   x.extractLsb' 32 8, x.extractLsb' 40 8, x.extractLsb' 48 8, x.extractLsb' 56 8]

def packed (bytes : List (BitVec 8)) : Address :=
  bytes[7]! ++ bytes[6]! ++ bytes[5]! ++ bytes[4]! ++ bytes[3]! ++ bytes[2]! ++ bytes[1]! ++ bytes[0]!

theorem packed_wordBytes (x : Address) : packed (wordBytes x) = x := by
  change x.extractLsb' 56 8 ++ x.extractLsb' 48 8 ++ x.extractLsb' 40 8 ++ x.extractLsb' 32 8 ++
    x.extractLsb' 24 8 ++ x.extractLsb' 16 8 ++ x.extractLsb' 8 8 ++ x.extractLsb' 0 8 = x
  simp only [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 56 = 48 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 48 = 40 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 40 = 32 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 32 = 24 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8 + 8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0 + 8), BitVec.extractLsb'_eq_self]

theorem write64_bytes (mem : Memory) (a x : Address) :
    mem.write64 a x = mem.writeBytes a (wordBytes x) := by
  simp only [Memory.write64, wordBytes, Memory.writeBytes, BitVec.add_zero]
  repeat rw [BitVec.add_assoc]
  rfl

theorem append_word_pair (mem : Memory) (base : Address) (bytes : List (BitVec 8)) (x y : Address) :
    let a := base + BitVec.ofNat 64 bytes.length
    (((mem.writeBytes base bytes).write64 a x).write64 (a + 8) y) =
      mem.writeBytes base (bytes ++ (wordBytes x ++ wordBytes y)) := by
  simp only [write64_bytes]
  rw [writeBytes_append mem base bytes]
  rw [writeBytes_append (mem.writeBytes base bytes) (base + BitVec.ofNat 64 bytes.length)]
  rfl

theorem read64_bytes (mem : Memory) (a : Address) :
    mem.read64 a = packed (readBytes mem a 8) := by
  simp only [Memory.read64, packed, readBytes, BitVec.add_zero]
  repeat rw [BitVec.add_assoc]
  rfl

theorem read64_write64 (mem : Memory) (a x : Address) : (mem.write64 a x).read64 a = x := by
  rw [write64_bytes, read64_bytes]
  change packed (readBytes (mem.writeBytes a (wordBytes x)) a (wordBytes x).length) = x
  rw [read_written _ _ _ (by change 8 ≤ 2 ^ 64; decide), packed_wordBytes]

theorem write64_outside (mem : Memory) (a p x : Address) (apart : ¬Within a 8 p) :
    (mem.write64 a x).cells p = mem.cells p := by
  rw [write64_bytes]
  exact writeBytes_outside mem a p (wordBytes x) apart

theorem read64_write64_disjoint (mem : Memory) (a p x : Address)
    (apart : ∀ i < 8, ¬Within p 8 (a + BitVec.ofNat 64 i)) :
    (mem.write64 p x).read64 a = mem.read64 a := by
  rw [write64_bytes, read64_bytes, read64_bytes mem]
  congr 1
  apply readBytes_outside
  rintro _ ⟨i, hi, rfl⟩
  exact apart i hi

theorem read32_agrees {a : Address} {before after : Memory}
    (same : ∀ i < 4, after.cells (a + BitVec.ofNat 64 i) = before.cells (a + BitVec.ofNat 64 i)) :
    after.read32 a = before.read32 a := by
  simp only [Memory.read32, Memory.read8]
  rw [same 0 (by decide), same 1 (by decide), same 2 (by decide), same 3 (by decide)]

private theorem initialized (mem : Memory) (write : Address) (byte : BitVec 8) :
    (mem.write8 write byte).isLazyFree write = false := by
  cases raw : mem.rawPerm write <;> simp [Memory.isLazyFree, Memory.write8, raw]

private theorem write_byte_preserves_read (mem : Memory) (write addr : Address) (byte : BitVec 8)
    (width : Nat) (readable : mem.canRead addr width = true) :
    (mem.write8 write byte).canRead addr width = true := by
  induction width generalizing addr with
  | zero => rfl
  | succ width ih =>
    have split := canRead_split mem addr 1 width
    rw [Nat.add_comm] at split
    rw [split] at readable
    obtain ⟨first, tail⟩ := Bool.and_eq_true_iff.mp readable
    rw [Nat.add_comm width 1, canRead_split]
    refine Bool.and_eq_true_iff.mpr ⟨?_, ih _ tail⟩
    have stable := Discv5.StoreBE.ARM64.write8_perm mem write addr byte
    by_cases q : addr = write
    · subst addr
      simp only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, initialized, Bool.not_false,
        stable, Bool.and_true] at first ⊢
      exact (Bool.and_eq_true_iff.mp first).1
    · have sameLazy : (mem.write8 write byte).isLazyFree addr = mem.isLazyFree addr := by
        simp [Memory.isLazyFree, Memory.write8, q]
      simpa only [Memory.canRead, Memory.allPerm, Memory.allNoLazyFree, stable, sameLazy] using first

theorem write_bytes_preserves_read (mem : Memory) (write addr : Address)
    (bytes : List (BitVec 8)) (width : Nat) (readable : mem.canRead addr width = true) :
    (mem.writeBytes write bytes).canRead addr width = true := by
  induction bytes generalizing mem write with
  | nil => exact readable
  | cons b tail ih =>
    exact ih _ _ (write_byte_preserves_read mem write addr b width readable)

theorem read_from_byte_grants (mem : Memory) (base : Address) (width : Nat)
    (grants : ∀ i < width, mem.canRead (base + BitVec.ofNat 64 i) 1 = true) :
    mem.canRead base width = true := by
  induction width generalizing base with
  | zero => rfl
  | succ width ih =>
    rw [Nat.add_comm width 1, canRead_split]
    refine Bool.and_eq_true_iff.mpr ⟨by simpa using grants 0 (by omega), ih _ ?_⟩
    intro i hi
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact grants (1 + i) (by omega)

end Discv5.Bucket.ARM64
