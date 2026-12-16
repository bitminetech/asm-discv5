import Proofs.Discv5NodesRecordWidth
import Proofs.Discv5RLPHeaderARM64

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline Discv5.LogDistance Arm64

theorem width (n : Address) (long : 55 < n.toNat) :
    ((71#64 - BitVec.ofNat 64 (countLeadingZeros n)) >>> 3) + 1#64 =
      BitVec.ofNat 64 (prefixWidth n) := by
  have bound : bitLength n ≤ 64 := bitLength_bound n 64
  have sub : 71#64 - BitVec.ofNat 64 (countLeadingZeros n) =
      BitVec.ofNat 64 (bitLength n + 7) := by
    change BitVec.ofNat 64 71 - _ = _
    rw [RLPHeader.ARM64.clz_width, BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) (by omega)]
    congr 1
    omega
  rw [sub, rounded_width n long]

end Discv5.NodesRecord.ARM64
