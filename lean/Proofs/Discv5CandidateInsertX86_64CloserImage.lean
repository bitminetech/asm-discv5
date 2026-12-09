import Proofs.Discv5CandidateInsertX86_64CloserCall

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

theorem Frame.closerImage {a : Authority} {s : Cpu} {m : Mem} (entry : Entry a s) (frame : Frame s m) :
    Discv5.Model.Closer.X86_64.ImageLoaded (closerPC s.rip) m := by
  intro i
  refine Eq.trans ?_ (entry.closerImage i)
  unfold Discv5.Model.Closer.X86_64.codeBytes
  apply List.map_congr_left
  intro k member
  rw [frame]
  intro inStack
  have region : (⟨closerPC s.rip, Discv5.Model.Closer.Image.x86_64Bytes.length⟩ : Region) ∈ code s.rip := by simp [code]
  have valid := entry.codeValid _ region
  apply (entry.writableSeparate _ (List.mem_append_left _ region)).1 _ ?_ inStack
  have bounds : ∀ i : Fin 18, Discv5.Model.Closer.X86_64.offsets[i.val]! +
      Discv5.Model.Closer.X86_64.instructions[i.val]!.len ≤
        Discv5.Model.Closer.Image.x86_64Bytes.length := by decide +kernel
  have inside := List.mem_range.mp member
  unfold Discv5.Model.Closer.X86_64.sitePC

  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact offset_in valid (by
    change Discv5.Model.Closer.X86_64.offsets[i.val]! + k < _
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left inside _) (bounds i))


end Discv5.CandidateInsert.X86_64

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in)

theorem slot_valid {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat} (inside : i < count s) :
    (⟨slot s i, 32⟩ : Region).Valid := by
  have limit := entry.countLimit
  have valid := entry.lookupValid
  change (lookup s).toNat + Discv5.Reference.CandidateFind.lookupSize ≤ 2^64 at valid
  have off : 56 + i * 112 + 32 ≤ Discv5.Reference.CandidateFind.lookupSize := by
    unfold capacity Discv5.Reference.CandidateFind.capacity at limit
    unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset
      Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize
    omega
  change (lookup s + BitVec.ofNat 64 (56 + i * 112)).toNat + 32 ≤ 2^64
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

theorem slot_in_lookup {a : Authority} {s : Cpu} (entry : Entry a s) {i : Nat} (inside : i < count s)
    {p : Address} (hp : (⟨slot s i, 32⟩ : Region).Contains p) : (lookupLoan s).Contains p := by
  have limit := entry.countLimit
  have valid := entry.lookupValid
  change (lookup s).toNat + Discv5.Reference.CandidateFind.lookupSize ≤ 2^64 at valid
  have off : 56 + i * 112 + 32 ≤ Discv5.Reference.CandidateFind.lookupSize := by
    unfold capacity Discv5.Reference.CandidateFind.capacity at limit
    unfold Discv5.Reference.CandidateFind.lookupSize Discv5.Reference.CandidateFind.arrayOffset
      Discv5.Reference.CandidateFind.capacity Discv5.Reference.CandidateFind.slotSize
    omega
  change (slot s i).toNat ≤ p.toNat ∧ p.toNat < (slot s i).toNat + 32 at hp
  change (lookup s).toNat ≤ p.toNat ∧ p.toNat < (lookup s).toNat + Discv5.Reference.CandidateFind.lookupSize
  have slotNat : (slot s i).toNat = (lookup s).toNat + 56 + i * 112 := by
    change (lookup s + BitVec.ofNat 64 (56 + i * 112)).toNat = _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  rw [slotNat] at hp
  omega

end Discv5.CandidateInsert.X86_64
