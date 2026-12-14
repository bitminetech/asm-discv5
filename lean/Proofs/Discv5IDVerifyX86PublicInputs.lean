import Proofs.Discv5IDVerifyX86Trace
import ImportedProofs.Secp256k1Verify.X86_64.Requirements

namespace Discv5.IDVerify.X86_64

open X86
open Discv5.Imported
open Secp256k1Verify.X86_64 (nativeInput SamePublic)
open Secp256k1LiftX.X86_64 (returnPC)

def verifierBytes (initial : Cpu) : Secp256k1Verify.Input :=
  Secp256k1Verify.inputOfBytes (inputs initial).publicKey.toList (inputs initial).digest.toList
    (inputs initial).signature.data.toList

theorem PublicInput.verifierBytes_eq {s t : Cpu} (same : PublicInput s t) :
    verifierBytes s = verifierBytes t := by
  simp only [verifierBytes, same.key, same.digest, same.signature]

theorem PublicInput.verifier {base : Val} {layout : LinkLayout} {s t u v : Cpu}
    (same : PublicInput s t) (left : VerifyBoundary base layout s u) (right : VerifyBoundary base layout t v)
    (bytesLeft : nativeInput u = verifierBytes s) (bytesRight : nativeInput v = verifierBytes t) :
    SamePublic u v := by
  have bytes := bytesLeft.trans (same.verifierBytes_eq.trans bytesRight.symm)
  have link : returnPC u = returnPC v := left.linkWord.trans right.linkWord.symm
  exact ⟨left.ip.trans right.ip.symm,
    left.stackPtr.trans ((congrArg (· - 256#64) same.stack).trans right.stackPtr.symm),
    left.keyPtr.trans (same.keyAddress.trans right.keyPtr.symm),
    left.hashPtr.trans ((congrArg (fun p => p - 248#64 + 160#64) same.stack).trans right.hashPtr.symm),
    left.signaturePtr.trans ((congrArg (· + 96#64) same.headerAddress).trans right.signaturePtr.symm),
    left.outputPtr.trans (same.outputAddress.trans right.outputPtr.symm), link,
    congrArg Secp256k1Verify.Input.tag bytes, congrArg Secp256k1Verify.Input.x bytes,
    congrArg Secp256k1Verify.Input.hash bytes, congrArg Secp256k1Verify.Input.r bytes,
    congrArg Secp256k1Verify.Input.s bytes⟩

end Discv5.IDVerify.X86_64
