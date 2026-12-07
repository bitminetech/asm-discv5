import Proofs.Discv5OwnedKeyRISCV64Fetch
import Proofs.Discv5OwnedKeyReference
import Proofs.Discv5ByteEqualRISCV64Fetch

noncomputable section

namespace Discv5.OwnedKey.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.Model.ByteEqual.RISCV64 (region_contains_offset)

def nameAddress (base : Address) (i : Candidate) : Address :=
  (names base).base + BitVec.ofNat 64 (start i)

theorem metadata_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (metadata base).Valid := by
  change (base + 114#64).toNat + 12 ≤ 2^64
  rw [BitVec.toNat_add]
  change (base.toNat + 114) % 2^64 + 12 ≤ 2^64
  have fits := entry.metadataValid
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem names_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (names base).Valid := by
  change (base + (-13808#64)).toNat + 33 ≤ 2^64
  rw [← BitVec.sub_eq_add_neg, BitVec.toNat_sub_of_le (by have lo := entry.calleeBelow; change 13808 ≤ base.toNat; omega)]
  change base.toNat - 13808 + 33 ≤ 2^64
  have high := base.isLt
  omega

theorem Frame.data {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) {addr : Address} (inside : InputData s base addr) :
    (view p t).byteAt addr = (view p s).byteAt addr := by
  have eq := frame.outside (p.physical addr) (fun ⟨a, stackHit, same⟩ =>
    entry.platform.disjoint addr a (.inr inside) stackHit same)
  exact congrArg (fun x : Option (BitVec 8) => x.getD 0) eq

theorem metadata_point {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Candidate) (k : Nat) (small : k < 2) :
    (metadata base).Contains (rowAddress base i.val + BitVec.ofNat 64 k) := by
  unfold rowAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_contains_offset _ (metadata_valid entry)
  change 2 * i.val + k < 12
  have bound := i.isLt
  omega

theorem name_point {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (i : Candidate) (k : Nat) (small : k < count i) :
    (names base).Contains (nameAddress base i + BitVec.ofNat 64 k) := by
  unfold nameAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply region_contains_offset _ (names_valid entry)
  change start i + k < Image.names.length
  have bound := table_bounds i
  omega

theorem Frame.lengthByte {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) (i : Candidate) (k : Nat) (small : k < 2) :
    (view p t).byteAt (rowAddress base i.val + BitVec.ofNat 64 k) = Image.metadata[2 * i.val + k]!.toBitVec := by
  rw [frame.data entry (.inr (.inl (metadata_point entry i k small)))]
  unfold rowAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have fits : 2 * i.val + k < Image.metadata.length := by
    change 2 * i.val + k < 12
    have bound := i.isLt
    omega
  exact entry.metadataLoaded _ fits

theorem Frame.nameByte {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) (i : Candidate) (k : Nat) (small : k < count i) :
    (view p t).byteAt (nameAddress base i + BitVec.ofNat 64 k) = (tableKey i)[k]! := by
  rw [frame.data entry (.inr (.inr (name_point entry i k small)))]
  unfold nameAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, table_byte i k small]
  have fits : start i + k < Image.names.length := by
    have bound := table_bounds i
    omega
  exact entry.namesLoaded _ fits

theorem input_size {s : Machine} {i : Candidate} (length : keyLength s = BitVec.ofNat 64 (count i)) :
    (input s).size = count i := by
  have present : ∀ j : Candidate, [2#64, 3, 4, 9].contains (BitVec.ofNat 64 (count j)) = true := by decide +kernel
  have numeric : ∀ j : Candidate, (BitVec.ofNat 64 (count j)).toNat = count j := by decide +kernel
  have yes : compared s = true := by unfold compared; rw [length, present i]
  simp only [input, yes, if_true, length, numeric i]

theorem name_extent {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) (i : Candidate) :
    (Region.mk (nameAddress base i) (count i)).Valid := by
  have total := names_valid entry
  have span := table_bounds i
  have size : (names base).size = Image.names.length := rfl
  have cap : (names base).base.toNat + Image.names.length ≤ 2^64 := by
    change (names base).base.toNat + (names base).size ≤ 2^64 at total
    rwa [size] at total
  have small : start i < 2^64 := by
    change start i + count i ≤ 33 at span
    omega
  change (nameAddress base i).toNat + count i ≤ 2^64
  unfold nameAddress
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have modBound := Nat.mod_le ((names base).base.toNat + start i) (2^64)
  omega

theorem count_word (i : Candidate) :
    Image.metadata[2 * i.val + 1]!.toBitVec.zeroExtend 64 = BitVec.ofNat 64 (count i) :=
  (by decide +kernel : ∀ k : Candidate,
    Image.metadata[2 * k.val + 1]!.toBitVec.zeroExtend 64 = BitVec.ofNat 64 (count k)) i

theorem start_word (i : Candidate) :
    Image.metadata[2 * i.val]!.toBitVec.zeroExtend 64 = BitVec.ofNat 64 (start i) :=
  (by decide +kernel : ∀ k : Candidate,
    Image.metadata[2 * k.val]!.toBitVec.zeroExtend 64 = BitVec.ofNat 64 (start k)) i

theorem count_nat (i : Candidate) : (BitVec.ofNat 64 (count i)).toNat = count i :=
  (by decide +kernel : ∀ k : Candidate, (BitVec.ofNat 64 (count k)).toNat = count k) i

theorem Frame.keyByte {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (frame : Frame p s t) (i : Candidate)
    (same : keyLength s = BitVec.ofNat 64 (count i)) (k : Nat) (hi : k < count i) :
    (view p t).byteAt (key s + BitVec.ofNat 64 k) = RISCV64.keyByte p s k := by
  have valid : k < (input s).size := input_size same ▸ hi
  exact frame.data entry (.inl (region_contains_offset _ entry.inputValid k valid))

end Discv5.OwnedKey.RISCV64
