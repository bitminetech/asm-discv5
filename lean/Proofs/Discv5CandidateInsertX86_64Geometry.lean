import Proofs.Discv5CandidateInsertX86_64EqualCall

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

theorem bv_add_left_comm (x y z : Address) : x + (y + z) = y + (x + z) := by
  rw [← BitVec.add_assoc, BitVec.add_comm x y, BitVec.add_assoc]

theorem relative_cancel (base delta off : Address) : base - delta + off - base = off - delta := by
  rw [BitVec.sub_eq_add_neg base delta, BitVec.add_comm base (-delta), BitVec.add_assoc, BitVec.add_comm base off, ← BitVec.add_assoc, BitVec.add_sub_cancel]
  rw [BitVec.add_comm]
  exact (BitVec.sub_eq_add_neg off delta).symm

theorem relative_difference (base off a b : Address) :
    base - a + off - (base - b) = off + (b - a) := by
  rw [BitVec.sub_eq_add_neg (base - a + off), BitVec.neg_sub, ← BitVec.add_assoc,
    ← BitVec.sub_eq_add_neg, relative_cancel, BitVec.sub_eq_add_neg off a,
    BitVec.add_assoc, BitVec.add_comm (-a) b, ← BitVec.sub_eq_add_neg]

theorem equal_outside_caller (base : Address) (i : Fin 14) :
    (Discv5.Model.ByteEqual.X86_64.sitePC (equalPC base) i - base).toNat ∉ offsets := by
  have checked : ∀ j : Fin 14,
      (BitVec.ofNat 64 Discv5.Model.ByteEqual.X86_64.offsets[j.val]! - 11232#64).toNat ∉ offsets := by
    decide +kernel
  change (base - 11232#64 + BitVec.ofNat 64 Discv5.Model.ByteEqual.X86_64.offsets[i.val]! - base).toNat ∉ offsets
  rw [relative_cancel]
  exact checked i

theorem equal_outside_find (base : Address) (i : Fin 14) :
    ¬(Discv5.Model.ByteEqual.X86_64.sitePC (equalPC base) i - findPC base).toNat <
      Discv5.CandidateFind.Image.x86_64Bytes.length := by
  have checked : ∀ j : Fin 14,
      ¬(BitVec.ofNat 64 Discv5.Model.ByteEqual.X86_64.offsets[j.val]! - 11072#64).toNat <
        Discv5.CandidateFind.Image.x86_64Bytes.length := by decide +kernel
  change ¬(base - 11232#64 + BitVec.ofNat 64 Discv5.Model.ByteEqual.X86_64.offsets[i.val]! - (base - 160#64)).toNat < _
  have arithmetic (off : Address) : base - 11232#64 + off - (base - 160#64) = off - 11072#64 := by
    simp [BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.neg_neg, BitVec.add_assoc, BitVec.add_comm, bv_add_left_comm, BitVec.add_right_neg, BitVec.add_left_neg]
    rw [bv_add_left_comm base off, ← BitVec.add_assoc base (-base), BitVec.add_right_neg]
    simp
  rw [arithmetic]
  exact checked i

theorem equal_return_outside (base : Address) (i : Fin 14) :
    equalResume base ≠ Discv5.Model.ByteEqual.X86_64.sitePC (equalPC base) i := by
  intro h
  have out := equal_outside_caller base i
  rw [← h] at out
  have member : (equalResume base - base).toNat ∈ offsets := by
    change (base + 44#64 - base).toNat ∈ offsets
    have relative : base + 44#64 - base = 44#64 := by
      simp only [BitVec.sub_eq_add_neg]
      bv_decide
    rw [relative]
    decide
  exact out member

end Discv5.CandidateInsert.X86_64
