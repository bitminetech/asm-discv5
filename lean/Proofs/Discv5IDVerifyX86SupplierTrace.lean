import Proofs.Discv5IDVerifySupplierPublic
import Proofs.Discv5IDVerifyX86Supplier
import Proofs.Discv5IDVerifyX86VerifierLoader
import Proofs.Discv5IDVerifyX86Inputs

namespace Discv5.IDVerify.Supplier.X86_64
open Crypto.Secp256k1.Verify.X86_64
open Discv5.IDVerify.X86_64

set_option maxHeartbeats 2300000
set_option maxRecDepth 26000

theorem at_verifier {base : BitVec 64} {layout : LinkLayout} {s t entry}
    (c d : Call base) (left : c.Environment) (right : d.Environment)
    (a : VerifyBoundary entry layout s c.cpu)
    (b : VerifyBoundary entry layout t d.cpu)
    (cx : Inputs c (inputs s)) (dy : Inputs d (inputs t))
    (p : PublicInput s t) :
    ∃ f g trace, c.Execution left trace f ∧ d.Execution right trace g ∧
      Answer c (inputs s) f ∧ Answer d (inputs t) g := by
  obtain ⟨key,digest,first,last⟩ := Reads.same cx dy p.key p.digest p.signature
  apply paired _ _ _ _ _ _ cx dy
  exact ⟨a.stackPtr.trans ((congrArg (· - 256#64) p.stack).trans b.stackPtr.symm),
    a.keyPtr.trans (p.keyAddress.trans b.keyPtr.symm),
    a.outputPtr.trans (p.outputAddress.trans b.outputPtr.symm),
    a.linkWord.trans b.linkWord.symm,key,digest,first,last,
    a.hashPtr.trans ((congrArg (fun sp => sp - 248#64 + 160#64) p.stack).trans b.hashPtr.symm),
    a.signaturePtr.trans ((congrArg (· + 96#64) p.headerAddress).trans b.signaturePtr.symm)⟩

end Discv5.IDVerify.Supplier.X86_64
