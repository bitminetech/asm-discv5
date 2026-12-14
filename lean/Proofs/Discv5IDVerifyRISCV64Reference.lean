import Proofs.Discv5IDVerifyReference
import Proofs.Discv5IDVerifyOctets
import Proofs.Discv5IDVerifyRISCV64Verify
import Proofs.Discv5IDVerifyRISCV64Exit

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64
open Discv5.Imported
open AES128GHASH.RV64 (octets)

theorem native_input (s : CPU) :
    Secp256k1Verify.RISCV64.nativeInput s =
      Secp256k1Verify.inputOfBytes (octets s.mem (s.reg 10) 33)
        (octets s.mem (s.reg 11) 32) (octets s.mem (s.reg 12) 64) := by
  have key := octets_drop s.mem (s.reg 10) 33 1
  have first := octets_take s.mem (s.reg 12) 64 32 (by decide)
  have last := octets_drop s.mem (s.reg 12) 64 32
  change (octets s.mem (s.reg 10) 33).drop 1 = octets s.mem (s.reg 10 + 1#64) 32 at key
  change (octets s.mem (s.reg 12) 64).drop 32 = octets s.mem (s.reg 12 + 32#64) 32 at last
  have tail (xs : List UInt8) : xs.tail = xs.drop 1 := by cases xs <;> rfl
  simp only [Secp256k1Verify.RISCV64.nativeInput, Secp256k1Verify.inputOfBytes,
    Secp256k1Verify.RISCV64.inputTag, Secp256k1Verify.RISCV64.inputX,
    Secp256k1Verify.RISCV64.hashValue, Secp256k1Verify.RISCV64.rValue,
    Secp256k1Verify.RISCV64.sValue, tail, key, first, last, readBigEndian_words]
  rw [show 33 = 32 + 1 from rfl, octets_head]

theorem linked_native_input (input : Input) (s : CPU)
    (key : octets s.mem (s.reg 10) 33 = input.publicKey.toList)
    (hash : octets s.mem (s.reg 11) 32 = input.digest.toList)
    (signature : octets s.mem (s.reg 12) 64 = input.signature.data.toList) :
    Secp256k1Verify.RISCV64.nativeInput s =
      Secp256k1Verify.inputOfBytes input.publicKey.toList input.digest.toList input.signature.data.toList := by
  rw [native_input, key, hash, signature]

theorem linked_verify_input (input : Input) (s : CPU)
    (key : octets s.mem (s.reg 10) 33 = input.publicKey.toList)
    (hash : octets s.mem (s.reg 11) 32 = input.digest.toList)
    (signature : octets s.mem (s.reg 12) 64 = input.signature.data.toList) :
    Secp256k1Verify.reference (Secp256k1Verify.RISCV64.nativeInput s) = reference input := by
  rw [native_input, key, hash, signature]
  exact linked_reference input

theorem returned_reference {input : Input} {s out : CPU}
    (same : Secp256k1Verify.reference (Secp256k1Verify.RISCV64.nativeInput s) = reference input)
    (native : Secp256k1Verify.RISCV64.UserResult s out) :
    let final := statusExit out
    final.pc = out.pc + 4#64 ∧ final.reg 10 = BitVec.ofNat 64 (status (reference input)) ∧
    match reference input with
    | .invalidKey => ∀ p, (Secp256k1Verify.RISCV64.destination s).Contains p →
        final.mem.read8 p = s.mem.read8 p
    | .checked valid => final.mem.read64 (s.reg 13) = if valid then 1#64 else 0#64 := by
  have code := native.result.status
  have data := native.result.result
  rw [same] at code data
  rw [status_effect]
  cases result : reference input <;> rw [code] <;>
    simpa [result, status, Secp256k1Verify.Result.status, CPU.advance, CPU.put, CPU.reg] using data

end Discv5.IDVerify.RISCV64
