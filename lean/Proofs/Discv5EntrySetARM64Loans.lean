import Proofs.Discv5EntrySetARM64Stack
import Requirements.Discv5EntrySetARM64
import Proofs.Discv5ENREndpointARM64Steps

namespace Discv5.EntrySet.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in)
open Discv5.Zero.ARM64 (Within)

def piece (r : Region) (off width : Nat) : Region := ⟨r.base + BitVec.ofNat 64 off, width⟩

theorem piece_valid (r : Region) (valid : r.Valid) {off width : Nat} (fit : off + width ≤ r.size)
    (nonempty : off < r.size) : (piece r off width).Valid := by
  change r.base.toNat + r.size ≤ 2^64 at valid
  change (r.base + BitVec.ofNat 64 off).toNat + width ≤ 2^64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2^64 by omega),
    Nat.mod_eq_of_lt (show r.base.toNat + off < 2^64 by omega)]
  omega

theorem within_piece (r : Region) (valid : r.Valid) {off width : Nat} (fit : off + width ≤ r.size)
    {a : Address} (there : Within (piece r off width).base width a) : r.Contains a := by
  obtain ⟨i, hi, rfl⟩ := there
  change r.Contains (r.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in valid (by omega)

theorem within_region (r : Region) (valid : r.Valid) {a : Address} (there : Within r.base r.size a) :
    r.Contains a := by
  obtain ⟨i, hi, rfl⟩ := there
  exact offset_in valid hi

theorem read_piece (m : Memory) (r : Region) {off width : Nat} (fit : off + width ≤ r.size)
    (grant : m.canRead r.base r.size = true) : m.canRead (piece r off width).base width = true :=
  Discv5.ENREndpoint.ARM64.canRead_slice _ _ _ _ _ fit grant

theorem write_piece (m : Memory) (r : Region) {off width : Nat} (fit : off + width ≤ r.size)
    (grant : m.canWrite r.base r.size = true) : m.canWrite (piece r off width).base width = true := by
  unfold Memory.canWrite at grant ⊢
  rw [show r.size = off + (width + (r.size - (off + width))) by omega,
    Discv5.Zero.ARM64.allPerm_split (p := off), Discv5.Zero.ARM64.allPerm_split (p := width)] at grant
  exact (Bool.and_eq_true_iff.mp ((Bool.and_eq_true_iff.mp grant).2)).1

/-- Inactive table slots have the same native spacing as active entries.
Allocation and shift obligations use the checked bound on the selected slot. -/
def slotRegion (s : State) (i off width : Nat) : Region :=
  piece (table s) (8 + slotSize * i + off) width

theorem slot_region_base (s : State) (i off width : Nat) :
    (slotRegion s i off width).base = slotAddress s i + BitVec.ofNat 64 off := by
  change stateAddress s + BitVec.ofNat 64 countOffset + BitVec.ofNat 64 (8 + slotSize * i + off) =
    stateAddress s + BitVec.ofNat 64 entriesOffset + BitVec.ofNat 64 (slotSize * i) + BitVec.ofNat 64 off
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
  rw [show countOffset + (8 + slotSize * i + off) = entriesOffset + slotSize * i + off by
    unfold countOffset entriesOffset; omega]

theorem slot_fits {s : State} {i off width : Nat} (slot : i < capacity) (fits : off + width ≤ slotSize) :
    8 + slotSize * i + off + width ≤ (table s).size := by
  change i < 16 at slot
  change off + width ≤ 96 at fits
  change 8 + 96 * i + off + width ≤ 8 + 16 * 96
  omega

theorem slot_nonempty {s : State} {i off : Nat} (slot : i < capacity) (inside : off < slotSize) :
    8 + slotSize * i + off < (table s).size := by
  change i < 16 at slot
  change off < 96 at inside
  change 8 + 96 * i + off < 8 + 16 * 96
  omega

theorem slot_valid {s : State} (entry : Entry s) {i off width : Nat}
    (slot : i < capacity) (inside : off < slotSize) (fits : off + width ≤ slotSize) :
    (slotRegion s i off width).Valid :=
  piece_valid _ (entry.readValid _ (by simp [readRegions])) (slot_fits slot fits) (slot_nonempty slot inside)

theorem slot_subset {s : State} (entry : Entry s) {i off width : Nat}
    (slot : i < capacity) (fits : off + width ≤ slotSize) {a : Address}
    (there : Within (slotRegion s i off width).base width a) : (table s).Contains a :=
  within_piece _ (entry.readValid _ (by simp [readRegions])) (slot_fits slot fits) there

theorem slot_nat {s : State} (entry : Entry s) {i off width : Nat}
    (slot : i < capacity) (inside : off < slotSize) :
    (slotRegion s i off width).base.toNat = (table s).base.toNat + 8 + slotSize * i + off := by
  have total := entry.readValid (table s) (by simp [readRegions])
  change (table s).base.toNat + (table s).size ≤ 2^64 at total
  have fit := slot_nonempty (s := s) slot inside
  change ((table s).base + BitVec.ofNat 64 (8 + slotSize * i + off)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 8 + slotSize * i + off < 2^64 by omega),
    Nat.mod_eq_of_lt (show (table s).base.toNat + (8 + slotSize * i + off) < 2^64 by omega)]
  omega

theorem separate_slots {s : State} (entry : Entry s) {i j : Nat}
    (first : i < capacity) (second : j < capacity) (diff : i ≠ j) :
    (slotRegion s i 0 slotSize).Disjoint (slotRegion s j 0 slotSize) := by
  intro a left right
  unfold Region.Contains at left right
  rw [slot_nat (width := slotSize) entry first (by decide)] at left
  rw [slot_nat (width := slotSize) entry second (by decide)] at right
  change (table s).base.toNat + 8 + 96 * i + 0 ≤ a.toNat ∧
    a.toNat < (table s).base.toNat + 8 + 96 * i + 0 + 96 at left
  change (table s).base.toNat + 8 + 96 * j + 0 ≤ a.toNat ∧
    a.toNat < (table s).base.toNat + 8 + 96 * j + 0 + 96 at right
  omega

end Discv5.EntrySet.ARM64
