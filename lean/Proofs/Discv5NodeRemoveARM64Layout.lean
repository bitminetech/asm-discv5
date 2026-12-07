import Proofs.Discv5NodeRemoveARM64Finish

namespace Discv5.Model.NodeRemove.ARM64
open Arm64 Discv5.Baseline
open Discv5.Reference.NodeCount (slotAddress slots slotSize)
open Discv5.Reference.NodeRemove (qualifies scan scan_congr)

theorem linearAddress (base : Address) (i : Nat) (fits : base.toNat + i < 2^64) :
    (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
  have small : i < 2^64 := by omega
  simp [BitVec.toNat_add, Nat.mod_eq_of_lt small, Nat.mod_eq_of_lt fits]

theorem slotByte (table : Address) (i k : Nat) :
    slotAddress table i + BitVec.ofNat 64 k = table + BitVec.ofNat 64 (448 * i + k) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_comm]

theorem slotInside {table : Address} (valid : (tableExtent table).Valid)
    {i k : Nat} (index : i < slots) (field : k < slotSize) :
    (tableExtent table).Contains (slotAddress table i + BitVec.ofNat 64 k) := by
  rw [slotByte]
  change table.toNat + slots * slotSize ≤ 2^64 at valid
  unfold slots at index valid
  unfold slotSize at field valid
  rw [show (tableExtent table).Contains (table + BitVec.ofNat 64 (448 * i + k)) ↔
    table.toNat ≤ (table + BitVec.ofNat 64 (448 * i + k)).toNat ∧
      (table + BitVec.ofNat 64 (448 * i + k)).toNat < table.toNat + 442 * 448 from Iff.rfl]
  rw [linearAddress table _ (by omega)]
  omega

theorem byteDistinct {table : Address} (valid : (tableExtent table).Valid)
    {i j k l : Nat} (inside_i : i < slots) (inside_j : j < slots)
    (field_k : k < slotSize) (field_l : l < slotSize) (different : k ≠ l) :
    slotAddress table i + BitVec.ofNat 64 k ≠ slotAddress table j + BitVec.ofNat 64 l := by
  rw [slotByte, slotByte]
  intro same
  have numeric := congrArg BitVec.toNat same
  change table.toNat + slots * slotSize ≤ 2^64 at valid
  unfold slots at inside_i inside_j valid
  unfold slotSize at field_k field_l valid
  rw [linearAddress table _ (by omega), linearAddress table _ (by omega)] at numeric
  omega

theorem slot_nonzero {table : Address} (valid : (tableExtent table).Valid)
    (nonzero : table ≠ 0#64) {i : Nat} (index : i < slots) : slotAddress table i ≠ 0#64 := by
  have bound := slotInside valid index (k := 0) (by decide)
  have lower : table.toNat ≤ (slotAddress table i + 0#64).toNat := bound.1
  have nonzero_nat : table.toNat ≠ 0 := fun h => nonzero (BitVec.eq_of_toNat_eq h)
  intro h
  rw [h] at lower
  have no : (0#64 + 0#64).toNat = 0 := rfl
  omega

theorem codeByte {base : Address} (valid : (codeExtent base).Valid)
    (site : Fin 32) {j : Nat} (inside : j < 4) :
    (codeExtent base).Contains (sitePC base site + BitVec.ofNat 64 j) := by
  unfold sitePC
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change base.toNat + 128 ≤ 2^64 at valid
  have siteBound := site.isLt
  unfold codeExtent Region.Contains
  dsimp only
  rw [linearAddress base _ (by omega)]
  omega

theorem scratchByte {s : State} (valid : (scratchExtent s).Valid) {off j : Nat}
    (inside : off + j < 32) :
    (scratchExtent s).Contains (scratch s + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  change (scratch s).toNat + 32 ≤ 2^64 at valid
  unfold scratchExtent Region.Contains
  dsimp only
  rw [linearAddress (scratch s) _ (by omega)]
  omega

theorem separate {r1 r2 : Region} (disjoint : r1.Disjoint r2) {a b : Address}
    (one : r1.Contains a) (two : r2.Contains b) : a ≠ b := by
  intro same
  subst b
  exact disjoint a one two

theorem clear_scan_unchanged {s : State} {table : Address} {index : Nat}
    (valid : (tableExtent table).Valid) (inside : index < slots)
    (selected : removed s = slotAddress table index)
    (wasMember : initialMarker s = 1#8) (bucket : BitVec 8) :
    scan (slotAt (clear s) table) bucket slots = scan (slotAt s.mem table) bucket slots := by
  have bucketSame (i : Nat) (hi : i < slots) :
      (slotAt (clear s) table i).bucket = (slotAt s.mem table i).bucket := by
    change (s.mem.write8 (removed s + 104#64) 0).read8 (slotAddress table i + 105#64) = _
    apply write8_read8_other
    rw [selected]
    exact byteDistinct valid hi inside (by decide) (by decide) (by decide)
  have addedSame (i : Nat) (hi : i < slots) :
      (slotAt (clear s) table i).added = (slotAt s.mem table i).added := by
    change (s.mem.write8 (removed s + 104#64) 0).read64 (slotAddress table i + 120#64) = _
    apply write8_read64_other
    intro j hj
    rw [selected, BitVec.add_assoc, show 120#64 = BitVec.ofNat 64 120 from rfl, ← BitVec.ofNat_add]
    exact byteDistinct valid hi inside (by unfold slotSize; omega) (by decide) (by omega)
  apply scan_congr _ addedSame
  intro i hi
  unfold qualifies
  rw [bucketSame i hi]
  change (((s.mem.write8 (removed s + 104#64) 0).read8 (slotAddress table i + 104#64) == 2#8) &&
    ((slotAt s.mem table i).bucket == bucket)) =
    ((s.mem.read8 (slotAddress table i + 104#64) == 2#8) && ((slotAt s.mem table i).bucket == bucket))
  by_cases same : slotAddress table i + 104#64 = removed s + 104#64
  · rw [same, write8_read8_same, show s.mem.read8 (removed s + 104#64) = 1#8 from wasMember]
    rfl
  · rw [write8_read8_other _ _ _ _ same]

end Discv5.Model.NodeRemove.ARM64
