import Reference.Discv5RLPHeader
import Proofs.Discv5LogDistance

namespace Discv5.RLPHeader

open Discv5.LogDistance

theorem lengthBytes_bound (length : BitVec 64) : lengthBytes length ≤ 8 := by
  have h : bitLength length ≤ 64 := bitLength_bound length 64
  unfold lengthBytes
  omega

theorem lengthBytes_positive (length : BitVec 64) (h : 55 < length.toNat) : 0 < lengthBytes length := by
  have nz : length ≠ 0#64 := fun he => by rw [he] at h; contradiction
  have positive : bitLength length ≠ 0 := fun he => nz ((bitLength_zero_iff _).mp he)
  unfold lengthBytes
  omega

theorem reference_length (length base : BitVec 64) :
    (reference length base).length = if length.toNat ≤ 55 then 1 else lengthBytes length + 1 := by
  by_cases h : length.toNat ≤ 55 <;> simp [reference, payload, h]

theorem reference_bound (length base : BitVec 64) : (reference length base).length ≤ 9 := by
  rw [reference_length]
  have := lengthBytes_bound length
  split <;> omega

end Discv5.RLPHeader
