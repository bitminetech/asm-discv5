import Proofs.Discv5IPFitsARM64Step

namespace Discv5.IPFits.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length read_from_byte_grants)
open Discv5.ENREndpoint.ARM64 (canRead_same read64_same)

theorem loan_valid {s : State} (entry : Entry s) :
    (contextLoan s).Valid ∧ (candidateLoan s).Valid ∧ (policyLoan s).Valid ∧ (tableLoan s).Valid := by
  have ctx := entry.contextValid
  have ep := entry.candidateValid
  have table := entry.tableValid
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (s.readReg64 .x0 + 8#64).toNat + 8 ≤ 2^64
    rw [BitVec.toNat_add]
    change ((s.readReg64 .x0).toNat + 8) % 2^64 + 8 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change (candidateBase s + 8#64).toNat + 24 ≤ 2^64
    rw [BitVec.toNat_add]
    change ((candidateBase s).toNat + 8) % 2^64 + 24 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change (stateBase s + 0x808#64).toNat + 40 ≤ 2^64
    rw [BitVec.toNat_add]
    change ((stateBase s).toNat + 0x808) % 2^64 + 40 ≤ 2^64
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  · change (stateBase s + 0x830#64).toNat + slots * stride ≤ 2^64
    rw [BitVec.toNat_add]
    change ((stateBase s).toNat + 0x830) % 2^64 + slots * stride ≤ 2^64
    rw [Nat.mod_eq_of_lt (by unfold slots stride at table; omega)]
    exact table

theorem spill_same {s : State} (entry : Entry s) {region : Region}
    (apart : region.Disjoint (stack s)) {p : Address} (inside : region.Contains p) :
    (spilled s).cells p = s.mem.cells p :=
  stack_prefix_outside entry (by rw [saved_length]; decide) (apart p inside)

theorem loan_footprint {s : State} (entry : Entry s) {region : Region}
    (valid : region.Valid) (apart : region.Disjoint (stack s))
    {off width : Nat} (fits : off + width ≤ region.size) :
    ∀ i < width, (spilled s).cells (region.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) =
      s.mem.cells (region.base + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact spill_same entry apart (offset_in valid (by omega))

theorem spill_read {s : State} (entry : Entry s) {region : Region}
    (valid : region.Valid) (apart : region.Disjoint (stack s))
    (grant : ∀ i < region.size, s.mem.canRead (region.base + BitVec.ofNat 64 i) 1 = true)
    {off width : Nat} (fits : off + width ≤ region.size) :
    (spilled s).canRead (region.base + BitVec.ofNat 64 off) width = true := by
  refine (canRead_same _ _ (loan_footprint entry valid apart fits)).trans ?_
  apply read_from_byte_grants
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact grant (off + i) (by omega)

theorem context_spill {s : State} (entry : Entry s) :
    (spilled s).canRead (context s) 8 = true ∧ (spilled s).read64 (context s) = stateBase s := by
  have same (i : Nat) (hi : i < 8) :
      (spilled s).cells (context s + BitVec.ofNat 64 i) =
      s.mem.cells (context s + BitVec.ofNat 64 i) :=
    spill_same entry (entry.separateFrame (contextLoan s) (by simp))
      (offset_in (loan_valid entry).1 hi)
  exact ⟨(canRead_same _ _ same).trans entry.contextRead, read64_same _ same⟩

theorem slot_offset_fits {i off width : Nat} (listed : i < slots) (within : off + width ≤ stride) :
    i * stride + off + width ≤ slots * stride := by
  unfold slots stride at *
  omega

theorem policy_word {s : State} (entry : Entry s) (off : Nat) (fits : off + 8 ≤ 40) :
    let a := stateBase s + 0x808#64 + BitVec.ofNat 64 off
    (spilled s).canRead a 8 = true ∧ (spilled s).read64 a = s.mem.read64 a := by
  have valid := (loan_valid entry).2.2.1
  have apart := entry.separateFrame (policyLoan s) (by simp)
  exact ⟨spill_read entry valid apart entry.policyRead fits,
    read64_same _ (loan_footprint entry valid apart fits)⟩

theorem candidate_word {s : State} (entry : Entry s) (off : Nat) (fits : off + 8 ≤ 24) :
    let a := candidateBase s + 8#64 + BitVec.ofNat 64 off
    (spilled s).canRead a 8 = true ∧ (spilled s).read64 a = s.mem.read64 a := by
  have valid := (loan_valid entry).2.1
  have apart := entry.separateFrame (candidateLoan s) (by simp)
  exact ⟨spill_read entry valid apart entry.candidateRead fits,
    read64_same _ (loan_footprint entry valid apart fits)⟩

theorem slot_address_add (s : State) (i off : Nat) :
    slotBase s i + BitVec.ofNat 64 off = tableBase s + BitVec.ofNat 64 (i * stride + off) := by
  rw [slotBase, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem slot_footprint {s : State} (entry : Entry s) {i off width : Nat}
    (listed : i < slots) (within : off + width ≤ stride) :
    ∀ n < width, (spilled s).cells (slotBase s i + BitVec.ofNat 64 off + BitVec.ofNat 64 n) =
      s.mem.cells (slotBase s i + BitVec.ofNat 64 off + BitVec.ofNat 64 n) := by
  rw [slot_address_add]
  exact loan_footprint entry (loan_valid entry).2.2.2
    (entry.separateFrame (tableLoan s) (by simp)) (slot_offset_fits listed within)

theorem slot_read {s : State} (entry : Entry s) {i off width : Nat}
    (listed : i < slots) (within : off + width ≤ stride) :
    (spilled s).canRead (slotBase s i + BitVec.ofNat 64 off) width = true := by
  rw [slot_address_add]
  exact spill_read entry (loan_valid entry).2.2.2
    (entry.separateFrame (tableLoan s) (by simp)) entry.tableRead (slot_offset_fits listed within)

end Discv5.IPFits.ARM64
