import Proofs.Discv5IDVerifySupplierPublic
import Proofs.Discv5IDVerifyARM64Supplier
import Proofs.Discv5IDVerifyARM64PublicPayload
import Proofs.Discv5IDVerifyARM64VerifySetup

namespace Discv5.IDVerify.Supplier.ARM64
open Crypto.Secp256k1.Verify.ARM64
open Discv5.IDVerify.ARM64

set_option maxHeartbeats 2300000
set_option maxRecDepth 26000

theorem at_verifier {base : BitVec 64} {layout : LinkLayout} {s t}
    (c d : Call base) (left : c.Environment) (right : d.Environment)
    (a : VerifyRegisters s c.cpu layout)
    (b : VerifyRegisters t d.cpu layout)
    (cx : Inputs c (inputs s)) (dy : Inputs d (inputs t))
    (p : PublicInput s t) :
    ∃ f g trace, c.Execution left trace f ∧ d.Execution right trace g ∧
      Answer c (inputs s) f ∧ Answer d (inputs t) g := by
  obtain ⟨key,digest,first,last⟩ := Reads.same cx dy p.keyBytes p.digest p.signatureBytes
  apply paired _ _ _ _ _ _ cx dy
  have h := p.geometry
  exact ⟨a.sp.trans ((congrArg (· - 288#64) h.stack).trans b.sp.symm),
    a.key.trans (h.key.trans b.key.symm),a.output.trans (h.output.trans b.output.symm),
    a.link.trans ((congrArg (· + 0x94#64) h.pc).trans b.link.symm),key,digest,first,last,
    a.digest.trans ((congrArg (fun sp => sp - 288#64 + 160#64) h.stack).trans b.digest.symm),
    a.signature.trans ((congrArg (· + 96#64) h.header).trans b.signature.symm)⟩

end Discv5.IDVerify.Supplier.ARM64
