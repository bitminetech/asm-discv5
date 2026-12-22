import ImportedProofs.Discv5ENRDecode.ARM64VerifyMapping
import ImportedProofs.Discv5ENRDecode.ARM64DigestGrants

namespace Discv5.ENRDecode.ARM64

open Arm64

theorem VerifyImageMap.transport {pc link : BitVec 64} {s t : State}
    (h : VerifyImageMap pc link s)
    (cells : ∀ a, (verifyImageRegion pc).Contains a → t.mem.cells a = s.mem.cells a) :
    VerifyImageMap pc link t :=
  h.transfer cells

end Discv5.ENRDecode.ARM64
