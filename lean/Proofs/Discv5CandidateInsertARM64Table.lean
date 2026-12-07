import Proofs.Discv5CandidateInsertARM64Prepare

namespace Discv5.CandidateInsert.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length)

theorem slot_offset (s : State) (i : Nat) :
    slot s i = lookup s + BitVec.ofNat 64 (56 + 112 * i) := by
  simp only [slot, Reference.CandidateFind.slotAddress, Reference.CandidateFind.arrayOffset,
    Reference.CandidateFind.slotSize, Nat.mul_comm i 112]

theorem slot_address_nat {s : State} (entry : Entry s) {i : Nat} (inside : i < capacity) :
    (slot s i).toNat = (lookup s).toNat + (56 + 112 * i) := by
  have extent := entry.lookupValid
  change (lookup s).toNat + 1848 ≤ 2^64 at extent
  change i < 16 at inside
  rw [slot_offset, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show 56 + 112*i < 2^64 by omega), Nat.mod_eq_of_lt (by omega)]

theorem slot_valid {s : State} (entry : Entry s) {i : Nat} (inside : i < capacity) :
    (Region.mk (slot s i) 112).Valid := by
  have extent := entry.lookupValid
  change (lookup s).toNat + 1848 ≤ 2^64 at extent
  change i < 16 at inside
  change (slot s i).toNat + 112 ≤ 2^64
  rw [slot_address_nat entry inside]
  omega

theorem slots_separate {s : State} (entry : Entry s) {i j : Nat}
    (left : i < capacity) (right : j < capacity) (ordered : i < j) :
    (Region.mk (slot s i) 112).Disjoint (Region.mk (slot s j) 112) := by
  intro p openLeft openRight
  change (slot s i).toNat ≤ p.toNat ∧ p.toNat < (slot s i).toNat + 112 at openLeft
  change (slot s j).toNat ≤ p.toNat ∧ p.toNat < (slot s j).toNat + 112 at openRight
  rw [slot_address_nat entry left] at openLeft
  rw [slot_address_nat entry right] at openRight
  omega

theorem slot_in_lookup {s : State} (entry : Entry s) {i j : Nat} (inside : i < capacity) (width : j < 112) :
    (lookupLoan s).Contains (slot s i + BitVec.ofNat 64 j) := by
  rw [slot_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  change i < 16 at inside
  exact offset_in entry.lookupValid (show 56 + 112*i + j < 1848 by omega)

theorem count_address_nat {s : State} (entry : Entry s) : (countAddress s).toNat = (lookup s).toNat + 48 := by
  have extent := entry.lookupValid
  change (lookup s).toNat + 1848 ≤ 2^64 at extent
  change (lookup s + 48#64).toNat = (lookup s).toNat + 48
  rw [BitVec.toNat_add]
  change ((lookup s).toNat + 48) % 2^64 = _
  exact Nat.mod_eq_of_lt (by omega)

theorem table_valid {s : State} (entry : Entry s) : (tableLoan s).Valid := by
  have extent := entry.lookupValid
  change (lookup s).toNat + 1848 ≤ 2^64 at extent
  change (countAddress s).toNat + 1800 ≤ 2^64
  rw [count_address_nat entry]
  omega

theorem slot_table_offset (s : State) (i : Nat) :
    slot s i = (tableLoan s).base + BitVec.ofNat 64 (8 + 112*i) := by
  rw [slot_offset]
  change lookup s + BitVec.ofNat 64 (56 + 112*i) = lookup s + BitVec.ofNat 64 48 + BitVec.ofNat 64 (8 + 112*i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.add_assoc]

theorem slot_in_table {s : State} (entry : Entry s) {i j : Nat} (inside : i < capacity) (width : j < 112) :
    (tableLoan s).Contains (slot s i + BitVec.ofNat 64 j) := by
  rw [slot_table_offset, BitVec.add_assoc, ← BitVec.ofNat_add]
  change i < 16 at inside
  exact offset_in (table_valid entry) (show 8 + 112*i + j < 1800 by omega)

theorem table_read_after_spills {s : State} (entry : Entry s) :
    (spilled s).canRead (lookup s) (lookupLoan s).size = true :=
  read_after_spills entry (saved := savedBytes s 6) (by rw [saved_length]; decide)
    entry.lookupValid entry.stackLookup entry.lookupRead

theorem count_read_after_spills {s : State} (entry : Entry s) :
    (spilled s).canRead (countAddress s) 8 = true :=
  read_subspan (table_read_after_spills entry) (offset := 48) (width := 8) (by
    change 48 + 8 ≤ 1848
    decide)

theorem slot_read_after_spills {s : State} (entry : Entry s) {i : Nat} (inside : i < capacity) :
    (spilled s).canRead (slot s i) 112 = true := by
  rw [slot_offset]
  apply read_subspan (table_read_after_spills entry)
  change i < 16 at inside
  change 56 + 112*i + 112 ≤ 1848
  omega

/-- The nested candidate lookup reserves the 96 bytes below the caller's
spill area. The two native stack frames remain disjoint. -/
def nestedFrame (s : State) : Region := ⟨(stack s).base, 96⟩

theorem nested_valid {s : State} (entry : Entry s) : (nestedFrame s).Valid := by
  have total := stack_valid entry
  change (stack s).base.toNat + 192 ≤ 2^64 at total
  change (stack s).base.toNat + 96 ≤ 2^64
  omega

theorem nested_within_stack {s : State} {p : Address} (hit : (nestedFrame s).Contains p) :
    (stack s).Contains p := by
  change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 96 at hit
  change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 192
  omega

theorem nested_disjoint {s : State} (entry : Entry s) : (nestedFrame s).Disjoint (frame s) := by
  intro p nested current
  change (stack s).base.toNat ≤ p.toNat ∧ p.toNat < (stack s).base.toNat + 96 at nested
  change (frame s).base.toNat ≤ p.toNat ∧ p.toNat < (frame s).base.toNat + 96 at current
  rw [stack_base_nat entry] at nested
  rw [frame_base_nat entry] at current
  have := entry.stackLower
  omega

theorem nested_read_after_spills {s : State} (entry : Entry s) {i : Nat} (inside : i < 96) :
    (spilled s).canRead ((nestedFrame s).base + BitVec.ofNat 64 i) 1 = true := by
  have same : (spilled s).cells ((nestedFrame s).base + BitVec.ofNat 64 i) =
      s.mem.cells ((nestedFrame s).base + BitVec.ofNat 64 i) :=
    spills_outside_frame entry (by rw [saved_length]; decide)
      (nested_disjoint entry _ (offset_in (nested_valid entry) inside))
  apply Eq.trans (Discv5.ENREndpoint.ARM64.canRead_same _ _ ?_) (entry.stackRead i (by omega))
  intro j hj
  have : j = 0 := by omega
  subst j
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same

theorem nested_write_after_spills {s : State} (entry : Entry s) :
    (spilled s).canWrite (nestedFrame s).base 96 = true := by
  have outer := entry.stackWrite
  unfold Memory.canWrite at outer ⊢
  rw [spilled, Discv5.Copy.ARM64.writeBytes_allPerm]
  exact (Bool.and_eq_true_iff.mp ((Discv5.Zero.ARM64.allPerm_split s.mem (stack s).base _ 96 96) ▸ outer)).1

end Discv5.CandidateInsert.ARM64
