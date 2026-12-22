import Proofs.Discv5IDVerifyReference
import Proofs.Discv5IDVerifyOctets
import Proofs.Discv5IDVerifyRISCV64Verify
import Proofs.Discv5IDVerifyRISCV64Exit

namespace Discv5.IDVerify.RISCV64

open Crypto.RISCV64
open Discv5.Imported
open AES128GHASH.RV64 (octets)

set_option maxRecDepth 35000
set_option maxHeartbeats 3200000
attribute [local irreducible] Supplier.RISCV64.value reference

theorem linked_native_input (input : Input) (s : CPU)
    (key : octets s.mem (s.reg 10) 33 = input.publicKey.toList)
    (hash : octets s.mem (s.reg 11) 32 = input.digest.toList)
    (signature : octets s.mem (s.reg 12) 64 = input.signature.data.toList) :
    Supplier.RISCV64.Bytes s input := ⟨key,hash,signature⟩

theorem returned_reference {input : Input} {s out : CPU}
    (same : Supplier.RISCV64.value s = reference input)
    (native : Supplier.RISCV64.UserResult s out) :
    let final := statusExit out
    final.pc = out.pc + 4#64 ∧ final.reg 10 = BitVec.ofNat 64 (status (reference input)) ∧
    match reference input with
    | .invalidKey => ∀ p, (Supplier.RISCV64.destination s).Contains p →
        final.mem.read8 p = s.mem.read8 p
    | .checked valid => final.mem.read64 (s.reg 13) = if valid then 1#64 else 0#64 := by
  have code := native.result.status
  have data := native.result.result
  rw [same] at code data
  rw [status_effect]
  cases result : reference input <;> rw [code] <;>
    simpa [result, status, Secp256k1Verify.Result.status, CPU.advance, CPU.put, CPU.reg] using data

end Discv5.IDVerify.RISCV64
