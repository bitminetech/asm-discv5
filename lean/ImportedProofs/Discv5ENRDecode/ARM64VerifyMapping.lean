import ImportedProofs.Discv5ENRDecode.ARM64DecompressMapping

namespace Discv5.ENRDecode.ARM64

open Arm64

abbrev verifyImageRegion := Discv5.IDVerify.Supplier.ARM64.region

abbrev VerifyImageMap (pc link : BitVec 64) (s : State) : Prop :=
  Check.Images pc link s.mem

end Discv5.ENRDecode.ARM64
