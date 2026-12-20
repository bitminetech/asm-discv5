import ImportedProofs.Secp256k1Sign.RecordWritten

namespace Discv5.RecordBuild
open Discv5.Baseline (Address)
open Discv5.Copy.ARM64 (Within)

theorem contains_offset {p q : Address} {size : Nat}
    (hit : (⟨p,size⟩ : Crypto.Baseline.Region).Contains q) : Within p size q := by
  simp only [Crypto.Baseline.Region.Contains] at hit
  have max := q.isLt
  refine ⟨q.toNat - p.toNat,by omega,?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [offset_nat (by omega)]
  omega

theorem skip_digest {work q : Address} {link : Bool}
    (away : ¬workspace work link q) : ¬(⟨work + 1776,32⟩ : Crypto.Baseline.Region).Contains q := by
  intro hit
  obtain ⟨j,hj,rfl⟩ := contains_offset hit
  apply away
  exact .inl ⟨1776+j,by omega,by rw [BitVec.ofNat_add,← BitVec.add_assoc];rfl⟩

end Discv5.RecordBuild
