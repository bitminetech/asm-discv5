import Reference.Discv5RLPUInt
import Proofs.Discv5RLPHeader

namespace Discv5.RLPUInt

theorem lengthBytes_bound (value : BitVec 64) : lengthBytes value ≤ 8 :=
  Discv5.RLPHeader.lengthBytes_bound value

theorem lengthBytes_positive (value : BitVec 64) (h : 128 ≤ value.toNat) : 0 < lengthBytes value :=
  Discv5.RLPHeader.lengthBytes_positive value (by omega)

theorem reference_length (value : BitVec 64) :
    (reference value).length = if value.toNat < 128 then 1 else lengthBytes value + 1 := by
  by_cases h : value.toNat < 128 <;> simp [reference, payload, h]

theorem reference_bound (value : BitVec 64) : (reference value).length ≤ 9 := by
  rw [reference_length]
  have := lengthBytes_bound value
  split <;> omega

end Discv5.RLPUInt
