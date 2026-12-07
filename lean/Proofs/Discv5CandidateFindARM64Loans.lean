import Proofs.Discv5CandidateFindARM64Stack

namespace Discv5.CandidateFind.ARM64

open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (offset_in savedBytes saved_length read_from_byte_grants)
open Discv5.ENREndpoint.ARM64 (canRead_same read64_same)

open Discv5.Reference.CandidateFind

theorem table_byte {s : State} (entry : Entry s) {index off : Nat} (listed : index < capacity)
    (within : off < slotSize) :
    (tableLoan s).Contains (slotAddress (lookup s) index + BitVec.ofNat 64 off) := by
  unfold slotAddress
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply offset_in entry.tableValid
  change arrayOffset + index * slotSize + off < lookupSize
  unfold lookupSize arrayOffset capacity slotSize at *
  omega

theorem table_span {s : State} (entry : Entry s) {index off w : Nat} (listed : index < capacity)
    (within : off + w ≤ slotSize) :
    ∀ i < w, (tableLoan s).Contains (slotAddress (lookup s) index + BitVec.ofNat 64 off + BitVec.ofNat 64 i) := by
  intro i hi
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact table_byte entry listed (by omega)

theorem spill_unchanged {s : State} (entry : Entry s) (n : Nat) (fits : n ≤ 6)
    {region : Region} (apart : region.Disjoint (stack s)) {address : Address}
    (inside : region.Contains address) :
    (s.mem.writeBytes (stack s).base (savedBytes s n)).cells address = s.mem.cells address :=
  stack_prefix_outside entry (by rw [saved_length]; omega) (apart _ inside)

theorem count_span {s : State} (entry : Entry s) (i : Nat) (inside : i < 8) :
    (tableLoan s).Contains (countAddress s + BitVec.ofNat 64 i) := by
  change (tableLoan s).Contains (lookup s + BitVec.ofNat 64 48 + BitVec.ofNat 64 i)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in entry.tableValid (show 48 + i < lookupSize by unfold lookupSize arrayOffset capacity slotSize; omega)

theorem count_spill {s : State} (entry : Entry s) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    m.canRead (countAddress s) 8 = true ∧ m.read64 (countAddress s) = s.mem.read64 (countAddress s) := by
  have same (i : Nat) (inside : i < 8) :
      (s.mem.writeBytes (stack s).base (savedBytes s 6)).cells (countAddress s + BitVec.ofNat 64 i) =
        s.mem.cells (countAddress s + BitVec.ofNat 64 i) :=
    spill_unchanged entry 6 (by decide) entry.stackTable (count_span entry i inside)
  exact ⟨(canRead_same _ _ same).trans entry.countRead, read64_same _ same⟩

theorem candidate_spill {s : State} (entry : Entry s) {index : Nat} (listed : index < count s)
    (i : Nat) (inside : i < 32) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    let a := slotAddress (lookup s) index + BitVec.ofNat 64 i
    m.canRead a 1 = true ∧ m.read8 a = s.mem.read8 a := by
  let address := slotAddress (lookup s) index + BitVec.ofNat 64 i
  have insideSlot : i < slotSize := by unfold slotSize; omega
  have cells := spill_unchanged entry 6 (by decide) entry.stackTable
    (table_byte entry (Nat.lt_of_lt_of_le listed entry.countLimit) insideSlot)
  have same (j : Nat) (hj : j < 1) :
      (s.mem.writeBytes (stack s).base (savedBytes s 6)).cells (address + BitVec.ofNat 64 j) =
        s.mem.cells (address + BitVec.ofNat 64 j) := by
    have : j = 0 := by omega
    subst j
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using cells
  exact ⟨(canRead_same address 1 same).trans (entry.candidateRead index listed i inside),
    congrArg (fun c => match c with | some (_, b) => b | none => 0#8) cells⟩

theorem needle_spill {s : State} (entry : Entry s) (i : Nat) (inside : i < 32) :
    let m := s.mem.writeBytes (stack s).base (savedBytes s 6)
    let a := needle s + BitVec.ofNat 64 i
    m.canRead a 1 = true ∧ m.read8 a = s.mem.read8 a := by
  let address := needle s + BitVec.ofNat 64 i
  have cells := spill_unchanged entry 6 (by decide) entry.stackNeedle (offset_in entry.needleValid inside)
  have same (j : Nat) (hj : j < 1) :
      (s.mem.writeBytes (stack s).base (savedBytes s 6)).cells (address + BitVec.ofNat 64 j) =
        s.mem.cells (address + BitVec.ofNat 64 j) := by
    have : j = 0 := by omega
    subst j
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using cells
  exact ⟨(canRead_same address 1 same).trans (entry.needleRead i inside), congrArg (fun c => match c with | some (_, b) => b | none => 0#8) cells⟩

end Discv5.CandidateFind.ARM64
