import ImportedProofs.Discv5RLPDecode.Bridge
import RlpProofs.ARM64.DecodeEqual
import RlpProofs.X86_64.DecodeVerified
import RlpProofs.RISCV64.DecodeEqual

namespace Discv5.RLPDecode

theorem arm64Supplier : Equal Rlp.ARM64.target :=
  of_supplier Rlp.ARM64.rlp_decode.equal

theorem x86Supplier : Equal Rlp.X86_64.target :=
  of_supplier Rlp.X86_64.rlp_decode.equal

/-- Supplier run used for its abstract instruction path and decoder result.
Its board premise describes Sail Machine mode. -/
theorem riscv64SupplierMachine : Equal Rlp.RISCV64.target :=
  of_supplier Rlp.RISCV64.rlp_decode.equal

end Discv5.RLPDecode
