import Proofs.Discv5CandidateInsertX86_64MutableCursor

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096

theorem slotBaseNat {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat} (inside : i < capacity) :
    (slot s i).toNat = (lookup s).toNat + 56 + i * 112 := by
  have valid := entry.lookupValid
  change (lookup s).toNat + Discv5.Reference.CandidateFind.lookupSize ≤ 2^64 at valid
  have off : 56 + i * 112 + 112 ≤ Discv5.Reference.CandidateFind.lookupSize := by
    unfold capacity Discv5.Reference.CandidateFind.capacity at inside
    unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset
      Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize
    omega
  change (lookup s + BitVec.ofNat 64 (56 + i * 112)).toNat = _
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem slotExtentValid {a : Authority} {s : Cpu} (entry : Entry a s) {i width : Nat}
    (inside : i < capacity) (fits : width ≤ 112) : (⟨slot s i, width⟩ : Region).Valid := by
  change (slot s i).toNat + width ≤ 2^64
  rw [slotBaseNat entry inside]
  have valid := entry.lookupValid
  change (lookup s).toNat + Discv5.Reference.CandidateFind.lookupSize ≤ 2^64 at valid
  unfold capacity Discv5.Reference.CandidateFind.capacity at inside
  unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset
    Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize at valid
  omega

theorem slotExtentTable {a : Authority} {s : Cpu} (entry : Entry a s) {i width : Nat}
    (inside : i < capacity) (fits : width ≤ 112) {p : Address}
    (hp : (⟨slot s i, width⟩ : Region).Contains p) : (tableLoan s).Contains p := by
  change (slot s i).toNat ≤ p.toNat ∧ p.toNat < (slot s i).toNat + width at hp
  change (countAddress s).toNat ≤ p.toNat ∧ p.toNat <
    (countAddress s).toNat + (Discv5.Reference.CandidateFind.lookupSize - 48)
  rw [slotBaseNat entry inside] at hp
  rw [tableBaseNat entry]
  unfold capacity Discv5.Reference.CandidateFind.capacity at inside
  unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset
    Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize
  omega

theorem slotsDisjoint {a : Authority} {s : Cpu} (entry : Entry a s) {i j : Nat}
    (left : i < capacity) (right : j < capacity) (distinct : i ≠ j) :
    (⟨slot s i, 112⟩ : Region).Disjoint ⟨slot s j, 112⟩ := by
  intro p hi hj
  change (slot s i).toNat ≤ p.toNat ∧ p.toNat < (slot s i).toNat + 112 at hi
  change (slot s j).toNat ≤ p.toNat ∧ p.toNat < (slot s j).toNat + 112 at hj
  rw [slotBaseNat entry left] at hi
  rw [slotBaseNat entry right] at hj
  omega

end Discv5.CandidateInsert.X86_64
