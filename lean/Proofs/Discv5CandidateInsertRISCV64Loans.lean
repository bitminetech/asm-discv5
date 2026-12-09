import Proofs.Discv5CandidateInsertRISCV64Memory

namespace Discv5.CandidateInsert.RISCV64

open Discv5.Baseline Discv5.RISCV64.LinkedFetch Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.Bucket.RISCV64 (Placement)

private theorem lookup_limit {p : Placement} {s : Machine} {base : Address}
    (entry : Entry p s base) : (lookup s).toNat + 1848 ≤ 2^64 :=
  entry.lookupValid

theorem count_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (countAddress s).toNat = (lookup s).toNat + 48 := by
  unfold countAddress
  rw [BitVec.toNat_add, show (48#64).toNat = 48 by rfl,
    Nat.mod_eq_of_lt (by have h := lookup_limit entry; omega)]

theorem table_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    (tableLoan s).Valid := by
  change (countAddress s).toNat + 1800 ≤ 2^64
  rw [count_nat entry]
  have := lookup_limit entry
  omega

theorem count_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base) :
    Span (tableLoan s) (countAddress s) 8 := by
  intro i fit
  exact offset_in_region (table_valid entry) (by change i < 1800; omega)

theorem table_within_lookup {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {a : Address} (inside : (tableLoan s).Contains a) : (lookupLoan s).Contains a := by
  change (countAddress s).toNat ≤ a.toNat ∧ a.toNat < (countAddress s).toNat + 1800 at inside
  rw [count_nat entry] at inside
  change (lookup s).toNat ≤ a.toNat ∧ a.toNat < (lookup s).toNat + 1848
  omega

theorem slot_offset (s : Machine) (i : Nat) : slot s i =
    countAddress s + BitVec.ofNat 64 (8 + i * 112) := by
  unfold slot Discv5.Reference.CandidateFind.slotAddress countAddress
  rw [show 48#64 = BitVec.ofNat 64 48 by rfl, address_offset]
  simp [Discv5.Reference.CandidateFind.arrayOffset, Discv5.Reference.CandidateFind.slotSize]; congr 1 <;> omega

theorem slot_nat {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fit : i < capacity) : (slot s i).toNat = (lookup s).toNat + (56 + i * 112) := by
  have valid := lookup_limit entry
  change i < 16 at fit
  change ((lookup s) + BitVec.ofNat 64 (56 + i * 112)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 56 + i * 112 < 2^64),
    Nat.mod_eq_of_lt (by omega : (lookup s).toNat + (56 + i * 112) < 2^64)]

theorem slot_valid {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fit : i < capacity) : (⟨slot s i, 112⟩ : Region).Valid := by
  change (slot s i).toNat + 112 ≤ 2^64
  rw [slot_nat entry fit]
  change i < 16 at fit
  have := lookup_limit entry
  omega

theorem slot_disjoint {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i j : Nat} (inI : i < capacity) (inJ : j < capacity) (distinct : i ≠ j) :
    (⟨slot s i, 112⟩ : Region).Disjoint ⟨slot s j, 112⟩ := by
  intro a hi hj
  change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 112 at hi
  change (slot s j).toNat ≤ a.toNat ∧ a.toNat < (slot s j).toNat + 112 at hj
  rw [slot_nat entry inI] at hi
  rw [slot_nat entry inJ] at hj
  omega

theorem slot_in_table {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fit : i < capacity) {a : Address} (inside : (⟨slot s i, 112⟩ : Region).Contains a) :
    (tableLoan s).Contains a := by
  change (slot s i).toNat ≤ a.toNat ∧ a.toNat < (slot s i).toNat + 112 at inside
  rw [slot_nat entry fit] at inside
  change (countAddress s).toNat ≤ a.toNat ∧ a.toNat < (countAddress s).toNat + 1800
  rw [count_nat entry]
  change i < 16 at fit
  omega

theorem slot_span {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i off n : Nat} (fit : i < capacity) (width : off + n ≤ 112) :
    Span (tableLoan s) (slot s i + BitVec.ofNat 64 off) n := by
  intro j hj
  rw [address_offset]
  exact slot_in_table entry fit (offset_in_region (slot_valid entry fit) (by change off + j < 112; omega))

theorem slot_succ (s : Machine) (i : Nat) : slot s i + 112#64 = slot s (i+1) := by
  unfold slot Discv5.Reference.CandidateFind.slotAddress
  rw [show 112#64 = BitVec.ofNat 64 112 by rfl, address_offset]
  simp only [Discv5.Reference.CandidateFind.slotSize, Nat.add_mul, Nat.one_mul, Nat.add_assoc]

theorem slot_state_aligned {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    {i : Nat} (fit : i < capacity) : (slot s i + 104#64).toNat % 8 = 0 := by
  have known := slot_nat entry fit
  have valid := slot_valid entry fit
  change (slot s i).toNat + 112 ≤ 2^64 at valid
  have alignment := entry.lookupAligned
  have sum : (slot s i).toNat + 104 < 2^64 := by omega
  rw [BitVec.toNat_add, show (104#64).toNat = 104 by rfl, Nat.mod_eq_of_lt sum, known]
  omega

end Discv5.CandidateInsert.RISCV64
