import Reference.Discv5Closer
import Proofs.Discv5LogDistanceEthLib

namespace Discv5.Reference.Closer

/-- The EthLib distance comparison has the same ordering test as the
machine proof's unsigned comparison of the XOR words. -/
theorem compare_unsigned (left right target : NodeId) :
    compare left right target =
      if (left ^^^ target).ult (right ^^^ target) then 1 else 0 := by
  unfold compare
  simp only [Discv5.LogDistance.ethlib_distance, BitVec.ult_iff_toNat_lt]

theorem compare_words (left right mask : Nat → BitVec 64) :
    compare (pack left 0 4) (pack right 0 4) (pack mask 0 4) = scan left right mask 0 4 := by
  rw [compare_unsigned]
  exact (scan_correct left right mask 0 4).symm

theorem compare_bytes (left right mask : Nat → BitVec 8) :
    compare (pack left 0 32) (pack right 0 32) (pack mask 0 32) = scan left right mask 0 32 := by
  rw [compare_unsigned]
  exact (scan_correct left right mask 0 32).symm

end Discv5.Reference.Closer
