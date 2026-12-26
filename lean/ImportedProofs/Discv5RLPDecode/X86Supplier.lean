import ImportedProofs.Discv5RLPDecode.Bridge
import RlpProofs.X86_64.DecodeVerified

namespace Discv5.RLPDecode

theorem x86Supplier : Equal Rlp.X86_64.target :=
  of_supplier Rlp.X86_64.rlp_decode.equal

end Discv5.RLPDecode
