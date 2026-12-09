import Proofs.Discv5EntrySetRISCV64ScanStart

namespace Discv5.EntrySet.RISCV64
open LeanRV64D Discv5.Baseline
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

def slotRegion (s : Machine) (i : Nat) : Region := ⟨slotAddress s i,96⟩

theorem slot_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fit : i < 16) :
    (slotAddress s i).toNat = (stateAddress s).toNat + 504 + 96 * i := by
  have bound := entry.stateValid
  simp only [entriesOffset,capacity,slotSize] at bound
  have off : 96 * i < 2^64 := by omega
  have first : (stateAddress s).toNat + 504 < 2^64 := by omega
  have total : (stateAddress s).toNat + 504 + 96 * i < 2^64 := by omega
  simp only [slotAddress,tableAddress,entriesOffset,slotSize,BitVec.toNat_add,BitVec.toNat_ofNat]
  simp only [show 504 % 2^64 = 504 by decide]
  rw [Nat.mod_eq_of_lt first,Nat.mod_eq_of_lt off,Nat.mod_eq_of_lt total]

theorem slot_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fit : i < 16) : (slotRegion s i).Valid := by
  change (slotAddress s i).toNat + 96 ≤ 2^64
  rw [slot_nat entry fit]
  have bound := entry.stateValid
  simp only [entriesOffset,capacity,slotSize] at bound
  omega

theorem slot_in_table {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fit : i < 16) : ∀ a, (slotRegion s i).Contains a → (table s).Contains a := by
  intro a inside
  have stateBound := entry.stateValid
  simp only [entriesOffset,capacity,slotSize] at stateBound
  have first : (stateAddress s).toNat + 496 < 2^64 := by omega
  have countNat : (countAddress s).toNat = (stateAddress s).toNat + 496 := by
    simp only [countAddress,countOffset,BitVec.toNat_add,BitVec.toNat_ofNat]
    simp only [show 496 % 2^64 = 496 by decide]
    exact Nat.mod_eq_of_lt first
  change (slotAddress s i).toNat ≤ a.toNat ∧ a.toNat < (slotAddress s i).toNat + 96 at inside
  change (countAddress s).toNat ≤ a.toNat ∧ a.toNat < (countAddress s).toNat + (8+capacity*slotSize)
  rw [slot_nat entry fit] at inside
  rw [countNat]
  simp only [capacity,slotSize]
  omega

theorem slots_disjoint {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i j : Nat} (fi : i < 16) (fj : j < 16) (apart : i ≠ j) :
    (slotRegion s i).Disjoint (slotRegion s j) := by
  intro a ai aj
  change (slotAddress s i).toNat ≤ a.toNat ∧ a.toNat < (slotAddress s i).toNat + 96 at ai
  change (slotAddress s j).toNat ≤ a.toNat ∧ a.toNat < (slotAddress s j).toNat + 96 at aj
  rw [slot_nat entry fi] at ai
  rw [slot_nat entry fj] at aj
  omega

theorem slot_writable {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fit : i < 16) {a : Address} (inside : (slotRegion s i).Contains a) : Writable s a :=
  ⟨table s,by simp [writeRegions],slot_in_table entry fit a inside⟩

theorem slot_readable {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fit : i < 16) {a : Address} (inside : (slotRegion s i).Contains a) : Readable s a :=
  ⟨table s,by simp [readRegions],slot_in_table entry fit a inside⟩

/-- Any bounded slice of a valid slot remains valid and inside that slot. -/
theorem slot_slice {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i off n : Nat} (fit : i < 16) (within : off < 96) (bound : off + n ≤ 96) :
    (⟨slotAddress s i + BitVec.ofNat 64 off,n⟩ : Region).Valid ∧
      ∀ a, (⟨slotAddress s i + BitVec.ofNat 64 off,n⟩ : Region).Contains a → (slotRegion s i).Contains a := by
  have valid := slot_valid entry fit
  change (slotAddress s i).toNat + 96 ≤ 2^64 at valid
  have offSmall : off < 2^64 := by omega
  have baseSmall : (slotAddress s i).toNat + off < 2^64 := by omega
  have address : (slotAddress s i + BitVec.ofNat 64 off).toNat = (slotAddress s i).toNat + off := by
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt offSmall,Nat.mod_eq_of_lt baseSmall]
  constructor
  · change (slotAddress s i + BitVec.ofNat 64 off).toNat + n ≤ 2^64
    rw [address]
    omega
  · intro a inside
    change (slotAddress s i + BitVec.ofNat 64 off).toNat ≤ a.toNat ∧
      a.toNat < (slotAddress s i + BitVec.ofNat 64 off).toNat + n at inside
    change (slotAddress s i).toNat ≤ a.toNat ∧ a.toNat < (slotAddress s i).toNat + 96
    rw [address] at inside
    omega

end Discv5.EntrySet.RISCV64
