import Proofs.Discv5IDVerifyX86Trace

namespace Discv5.IDVerify.X86_64

open X86
open Supplier.X86_64 (Data SamePublic)

theorem PublicInput.verifier {base : Val} {layout : LinkLayout} {s t u v : Cpu}
    (same : PublicInput s t) (left : VerifyBoundary base layout s u) (right : VerifyBoundary base layout t v)
    (bytesLeft : Data u (inputs s)) (bytesRight : Data v (inputs t)) : SamePublic u v := by
  obtain ⟨key,digest,first,last⟩ :=
    Supplier.Reads.same bytesLeft bytesRight same.key same.digest same.signature
  exact ⟨left.ip.trans right.ip.symm,
    left.stackPtr.trans ((congrArg (· - 256#64) same.stack).trans right.stackPtr.symm),
    left.keyPtr.trans (same.keyAddress.trans right.keyPtr.symm),
    left.outputPtr.trans (same.outputAddress.trans right.outputPtr.symm),
    left.linkWord.trans right.linkWord.symm,key,digest,first,last,
    left.hashPtr.trans ((congrArg (fun p => p - 248#64 + 160#64) same.stack).trans right.hashPtr.symm),
    left.signaturePtr.trans ((congrArg (· + 96#64) same.headerAddress).trans right.signaturePtr.symm)⟩

end Discv5.IDVerify.X86_64
