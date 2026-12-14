import Proofs.Discv5IDVerifyRISCV64Trace

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64
open Discv5.Imported
open Secp256k1Verify.RISCV64 (nativeInput SamePublic)

def verifierBytes (initial : CPU) : Secp256k1Verify.Input :=
  Secp256k1Verify.inputOfBytes (inputs initial).publicKey.toList (inputs initial).digest.toList
    (inputs initial).signature.data.toList

theorem PublicInput.verifierBytes_eq {s t : CPU} (same : PublicInput s t) :
    verifierBytes s = verifierBytes t := by
  simp only [verifierBytes, same.key, same.digest, same.signature]

theorem PublicInput.verifier {linked : LinkLayout} {s t a b u v : CPU}
    (same : PublicInput s t) (left : VerifierArguments linked s a u) (right : VerifierArguments linked t b v)
    (bytesLeft : nativeInput u = verifierBytes s) (bytesRight : nativeInput v = verifierBytes t) :
    SamePublic u v := by
  have frame : frameSP s = frameSP t := by simp only [frameSP, same.stack]
  have bytes := bytesLeft.trans (same.verifierBytes_eq.trans bytesRight.symm)
  exact ⟨left.ip.trans right.ip.symm,
    left.stackPtr.trans (frame.trans right.stackPtr.symm), left.returnPC.trans right.returnPC.symm,
    left.keyPtr.trans (same.keyAddress.trans right.keyPtr.symm),
    left.digestPtr.trans ((congrArg (· + 272#64) frame).trans right.digestPtr.symm),
    left.signaturePtr.trans ((congrArg (· + 96#64) same.headerAddress).trans right.signaturePtr.symm),
    left.outputPtr.trans (same.outputAddress.trans right.outputPtr.symm),
    congrArg Secp256k1Verify.Input.tag bytes, congrArg Secp256k1Verify.Input.x bytes,
    congrArg Secp256k1Verify.Input.hash bytes, congrArg Secp256k1Verify.Input.r bytes,
    congrArg Secp256k1Verify.Input.s bytes⟩

end Discv5.IDVerify.RISCV64
