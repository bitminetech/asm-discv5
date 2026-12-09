import Proofs.Discv5CandidateInsertX86_64Readback

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in writeN_outside)
set_option maxRecDepth 4096

theorem countSlotDisjoint {a : Authority} {initial : Cpu} (entry : Entry a initial)
    {index : Nat} (bound : index < capacity) :
    (⟨countAddress initial, 8⟩ : Region).Disjoint ⟨slot initial index, 112⟩ := by
  intro p count slotHit
  change (countAddress initial).toNat ≤ p.toNat ∧ p.toNat < (countAddress initial).toNat + 8 at count
  change (slot initial index).toNat ≤ p.toNat ∧ p.toNat < (slot initial index).toNat + 112 at slotHit
  rw [tableBaseNat entry] at count
  rw [slotBaseNat entry bound] at slotHit
  omega

theorem metadataValid {a : Authority} {initial : Cpu} (entry : Entry a initial)
    {index : Nat} (bound : index < capacity) : (⟨slot initial index + 104#64, 8⟩ : Region).Valid := by
  have valid := slotExtentValid entry bound (by decide : 112 ≤ 112)
  change (slot initial index).toNat + 112 ≤ 2^64 at valid
  change (slot initial index + 104#64).toNat + 8 ≤ 2^64
  rw [BitVec.toNat_add]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

theorem metadataInSlot {a : Authority} {initial : Cpu} (entry : Entry a initial)
    {index : Nat} (bound : index < capacity) {p : Address}
    (inside : (⟨slot initial index + 104#64, 8⟩ : Region).Contains p) :
    (⟨slot initial index, 112⟩ : Region).Contains p := by
  have valid := slotExtentValid entry bound (by decide : 112 ≤ 112)
  change (slot initial index).toNat + 112 ≤ 2^64 at valid
  change (slot initial index + 104#64).toNat ≤ p.toNat ∧ p.toNat < (slot initial index + 104#64).toNat + 8 at inside
  change (slot initial index).toNat ≤ p.toNat ∧ p.toNat < (slot initial index).toNat + 112
  rw [BitVec.toNat_add] at inside
  simp only [BitVec.toNat_ofNat] at inside
  rw [Nat.mod_eq_of_lt (by omega)] at inside
  omega

theorem metadataFrontDisjoint {a : Authority} {initial : Cpu} (entry : Entry a initial)
    {index : Nat} (bound : index < capacity) :
    (⟨slot initial index + 104#64, 8⟩ : Region).Disjoint ⟨slot initial index, 104⟩ := by
  intro p metadata front
  have valid := slotExtentValid entry bound (by decide : 112 ≤ 112)
  change (slot initial index).toNat + 112 ≤ 2^64 at valid
  change (slot initial index + 104#64).toNat ≤ p.toNat ∧ p.toNat < (slot initial index + 104#64).toNat + 8 at metadata
  change (slot initial index).toNat ≤ p.toNat ∧ p.toNat < (slot initial index).toNat + 104 at front
  rw [BitVec.toNat_add] at metadata
  simp only [BitVec.toNat_ofNat] at metadata
  rw [Nat.mod_eq_of_lt (by omega)] at metadata
  omega

theorem writeWordOutside (m : Mem) (addr value p : Address)
    (valid : (⟨addr, 8⟩ : Region).Valid) (outside : ¬(⟨addr, 8⟩ : Region).Contains p) :
    (m.writeSize .q addr value).read p = m.read p := by
  unfold Mem.writeSize
  apply writeN_outside
  intro j hj eq
  exact outside (eq ▸ offset_in valid hj)

theorem countValid {a : Authority} {initial : Cpu} (entry : Entry a initial) :
    (⟨countAddress initial, 8⟩ : Region).Valid := by
  have valid := entry.lookupValid
  change (lookup initial).toNat + Discv5.Reference.CandidateFind.lookupSize ≤ 2^64 at valid
  change (countAddress initial).toNat + 8 ≤ 2^64
  rw [tableBaseNat entry]
  unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset
    Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize at valid
  omega

end Discv5.CandidateInsert.X86_64
