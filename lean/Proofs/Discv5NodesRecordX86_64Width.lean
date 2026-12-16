import Proofs.Discv5NodesRecordWidth
import Models.Discv5NodesRecordX86_64

namespace Discv5.NodesRecord.X86_64
open Discv5.Baseline Discv5.LogDistance X86

private theorem bitLength_bsr (value : BitVec 64) (nonzero : value ≠ 0#64) :
    Value.bitScanReverse .q value = bitLength value - 1 := by
  have leading (n : Nat) : Value.clzN value n = n - bitLengthUpTo value n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      simp only [Value.clzN, bitLengthUpTo]
      split
      · omega
      · have := bitLength_bound value n
        omega
  have positive : bitLength value ≠ 0 := fun h => nonzero ((bitLength_zero_iff value).mp h)
  have bounded : bitLength value ≤ 64 := bitLength_bound value 64
  change 64 - 1 - Value.clzN (value &&& 18446744073709551615#64) 64 = _
  rw [show value &&& 18446744073709551615#64 = value from BitVec.and_allOnes, leading]
  change 64 - 1 - (64 - bitLength value) = _
  omega


theorem width (n : Address) (long : 55 < n.toNat) :
    ((BitVec.ofNat 64 (Value.bitScanReverse .q n) + 8#64) >>> 3) + 1#64 =
      BitVec.ofNat 64 (prefixWidth n) := by
  have nz : n ≠ 0#64 := by intro e; rw [e] at long; contradiction
  have pos : bitLength n ≠ 0 := fun h => nz ((bitLength_zero_iff n).mp h)
  rw [bitLength_bsr n nz]
  change ((BitVec.ofNat 64 _ + BitVec.ofNat 64 8) >>> 3) + _ = _
  rw [← BitVec.ofNat_add, show bitLength n - 1 + 8 = bitLength n + 7 by omega,
    rounded_width n long]

end Discv5.NodesRecord.X86_64
