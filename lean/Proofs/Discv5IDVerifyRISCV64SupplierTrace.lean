import Proofs.Discv5IDVerifySupplierPublic
import Proofs.Discv5IDVerifyRISCV64Supplier
import Proofs.Discv5IDVerifyRISCV64VerifierLoader
import Proofs.Discv5IDVerifyRISCV64Inputs

namespace Discv5.IDVerify.Supplier.RISCV64
open Crypto.Secp256k1.Verify.RISCV64
open Discv5.IDVerify.RISCV64

set_option maxHeartbeats 2300000
set_option maxRecDepth 26000

theorem at_verifier {base : BitVec 64} {layout : LinkLayout} {s t u v}
    (c d : SailCall base) (left : c.Environment) (right : d.Environment)
    (a : VerifierArguments layout s u c.cpu)
    (b : VerifierArguments layout t v d.cpu)
    (cx : Inputs c (inputs s)) (dy : Inputs d (inputs t))
    (p : PublicInput s t) :
    ∃ f g trace, c.Execution left trace f ∧ d.Execution right trace g ∧
      Answer c (inputs s) f ∧ Answer d (inputs t) g := by
  obtain ⟨key,digest,first,last⟩ := Reads.same cx dy p.key p.digest p.signature
  apply paired _ _ _ _ _ _ cx dy
  have sp : frameSP s = frameSP t := by unfold frameSP; rw [p.stack]
  exact ⟨a.stackPtr.trans (sp.trans b.stackPtr.symm),
    a.keyPtr.trans (p.keyAddress.trans b.keyPtr.symm),
    a.outputPtr.trans (p.outputAddress.trans b.outputPtr.symm),
    a.returnPC.trans b.returnPC.symm,key,digest,first,last,
    a.digestPtr.trans ((congrArg (· + 272#64) sp).trans b.digestPtr.symm),
    a.signaturePtr.trans ((congrArg (· + 96#64) p.headerAddress).trans b.signaturePtr.symm)⟩

end Discv5.IDVerify.Supplier.RISCV64
