import Proofs.Discv5IDVerifyRISCV64Trace

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64
open Discv5.Imported
open Discv5.IDVerify.Supplier.RISCV64 (Bytes SamePublic)

theorem PublicInput.verifier {linked : LinkLayout} {s t a b u v : CPU}
    (same : PublicInput s t) (left : VerifierArguments linked s a u) (right : VerifierArguments linked t b v)
    (bytesLeft : Bytes u (inputs s)) (bytesRight : Bytes v (inputs t)) :
    SamePublic u v := by
  have frame : frameSP s = frameSP t := by simp only [frameSP, same.stack]
  obtain ⟨key,digest,first,last⟩ := Supplier.Reads.same bytesLeft bytesRight same.key same.digest same.signature
  exact ⟨left.ip.trans right.ip.symm,
    left.stackPtr.trans (frame.trans right.stackPtr.symm),
    left.keyPtr.trans (same.keyAddress.trans right.keyPtr.symm),
    left.outputPtr.trans (same.outputAddress.trans right.outputPtr.symm),left.returnPC.trans right.returnPC.symm,
    key,digest,first,last,
    left.digestPtr.trans ((congrArg (· + 272#64) frame).trans right.digestPtr.symm),
    left.signaturePtr.trans ((congrArg (· + 96#64) same.headerAddress).trans right.signaturePtr.symm)⟩

end Discv5.IDVerify.RISCV64
