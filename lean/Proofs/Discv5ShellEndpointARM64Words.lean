import Proofs.Discv5ShellEndpointARM64Run
import Proofs.Discv5BucketARM64Memory

namespace Discv5.ShellEndpoint.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint read32_agrees)
open Discv5.ENREndpoint.ARM64 (word32Bytes write32_bytes)
open Discv5.Copy.ARM64 (readBytes read_written writeBytes_outside)

set_option maxRecDepth 7000
set_option maxHeartbeats 3800000

private theorem unequal_offsets (a : Address) (i j : Nat) (left : i < 32) (right : j < 32) (different : i ≠ j) :
    a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := by
  intro equal
  have lengths := congrArg BitVec.toNat ((BitVec.add_right_inj a).mp equal)
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2^64),
    Nat.mod_eq_of_lt (by omega : j < 2^64)] at lengths
  exact different lengths

private theorem cell_apart (p : Address) {i j k n : Nat} (left : i + k < 32) (right : j+n ≤ 32)
    (away : i+k < j ∨ j+n ≤ i+k) :
    ¬Discv5.Zero.ARM64.Within (p + BitVec.ofNat 64 j) n (p + BitVec.ofNat 64 i + BitVec.ofNat 64 k) := by
  rintro ⟨r, inside, eq⟩
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at eq
  exact unequal_offsets _ _ _ left (by omega) (by omega) eq

theorem read_other_word (m : Memory) (p v : Address) {i j : Nat} (iFit : i + 8 ≤ 32) (jFit : j + 8 ≤ 32)
    (gap : i + 8 ≤ j ∨ j + 8 ≤ i) :
    (m.write64 (p + BitVec.ofNat 64 j) v).read64 (p + BitVec.ofNat 64 i) =
      m.read64 (p + BitVec.ofNat 64 i) := by
  apply read64_write64_disjoint
  intro k hk
  exact cell_apart p (by omega) jFit (by omega)

theorem read_other_half (m : Memory) (p : Address) (v : BitVec 32) {i j : Nat}
    (iFit : i + 8 ≤ 32) (jFit : j + 4 ≤ 32) (gap : i + 8 ≤ j ∨ j + 4 ≤ i) :
    (m.write32 (p + BitVec.ofNat 64 j) v).read64 (p + BitVec.ofNat 64 i) =
      m.read64 (p + BitVec.ofNat 64 i) := by
  apply Discv5.ENREndpoint.ARM64.read64_same
  intro k hk
  rw [write32_bytes]
  have length : (word32Bytes v).length = 4 := rfl
  apply writeBytes_outside
  rw [length]
  exact cell_apart p (by omega) jFit (by omega)

theorem read32_written (m : Memory) (a : Address) (v : BitVec 32) :
    (m.write32 a v).read32 a = v := by
  let packed (bytes : List (BitVec 8)) : BitVec 32 :=
    bytes[3]! ++ bytes[2]! ++ bytes[1]! ++ bytes[0]!
  have read (n : Memory) : n.read32 a = packed (readBytes n a 4) := by
    simp [Memory.read32, readBytes, packed, BitVec.add_assoc]
  rw [write32_bytes, read]
  change packed (readBytes (m.writeBytes a (word32Bytes v)) a (word32Bytes v).length) = _
  rw [read_written _ _ _ (by change 4 ≤ 2^64; decide)]
  change v.extractLsb' 24 8 ++ v.extractLsb' 16 8 ++ v.extractLsb' 8 8 ++ v.extractLsb' 0 8 = v
  rw [BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 24 = 16+8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 16 = 8+8),
    BitVec.extractLsb'_append_extractLsb'_eq_extractLsb' (by decide : 8 = 0+8)]
  exact BitVec.extractLsb'_eq_self

theorem append_byte_assoc {a b : Nat} (high : BitVec a) (middle : BitVec b) (low : BitVec 8) :
    (high ++ middle) ++ low = high ++ (middle ++ low) :=
  BitVec.append_assoc

theorem read64_halves (m : Memory) (a : Address) :
    m.read64 a = m.read32 (a + 4#64) ++ m.read32 a := by
  simp [Memory.read64, Memory.read32, BitVec.add_assoc]
  let high := m.read8 (a + 7#64) ++ m.read8 (a + 6#64) ++ m.read8 (a + 5#64) ++ m.read8 (a + 4#64)
  let b3 := m.read8 (a + 3#64)
  let b2 := m.read8 (a + 2#64)
  let b1 := m.read8 (a + 1#64)
  let b0 := m.read8 a
  change (((high ++ b3) ++ b2) ++ b1) ++ b0 = high ++ (((b3 ++ b2) ++ b1) ++ b0)
  rw [append_byte_assoc high b3 b2, append_byte_assoc high (b3 ++ b2) b1,
    append_byte_assoc high ((b3 ++ b2) ++ b1) b0]

theorem read64_low (m : Memory) (a : Address) (v : BitVec 32) (before : m.read64 a = 0) :
    (m.write32 a v).read64 a = v.zeroExtend 64 := by
  have high : m.read32 (a + 4#64) = 0 := by
    rw [read64_halves] at before
    have eq := congrArg (fun word : BitVec 64 => word.extractLsb' 32 32) before
    change (m.read32 (a + 4#64) ++ m.read32 a).extractLsb' 32 32 = 0#32 at eq
    rw [BitVec.extractLsb'_append_eq_left] at eq
    exact eq
  have keep : (m.write32 a v).read32 (a + 4#64) = m.read32 (a + 4#64) := by
    apply read32_agrees
    intro i hi
    rw [write32_bytes]
    apply writeBytes_outside
    rintro ⟨j, hj, eq⟩
    have length : j < 4 := hj
    have hit : a + BitVec.ofNat 64 (4+i) = a + BitVec.ofNat 64 j := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc]
      exact eq
    exact unequal_offsets a (4+i) j (by omega) (by omega) (by omega) hit
  rw [read64_halves, keep, high, read32_written]
  exact (BitVec.setWidth_eq_append (x := v) (by decide : 32 ≤ 64)).symm

end Discv5.ShellEndpoint.ARM64
