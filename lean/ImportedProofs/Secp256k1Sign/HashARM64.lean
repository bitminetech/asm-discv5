import ImportedProofs.Secp256k1Sign.EntryARM64
import ImportedProofs.Secp256k1Sign.Payload
import Proofs.Discv5IDVerifyARM64Copy

namespace Discv5.IDSign.ARM64
open Arm64
open Discv5.Hash.ARM64
open Crypto.ARM64.Imported (memoryBytes32)
open Discv5.IDVerify.ARM64 (rawInput_octets)

open AES128GHASH.RV64 (octets)
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000

theorem hashed {base copy sha keccak calls} {s out : State} {seen : CallTrace} {x : Input}
    (admitted : Entry base copy sha keccak calls s)
    (run : Completed base copy sha keccak calls s out seen)
    (selected : selector s = 0) (size : s.readReg64 .x1 = 155#64)
    (packed : Copies s.mem (s.readReg64 .x0) x) :
    octets out.mem (digestAddress s) 32 = (Crypto.Reference.digest x.preimage).toList := by
  have h := _root_.ARM64.discv5_hash.equal.reference _ _ _ _ _ _ _ _ admitted run
  have payload : input s = x.preimage := by
    unfold input
    rw [size]
    exact packed.preimage (rawInput_octets _ _ 155)
  change _ ∧ memoryBytes32 out.mem (digestAddress s) =
    (Discv5.Hash.reference (selector s) (input s)).2.map UInt8.toBitVec at h
  rw [selected,payload] at h
  exact digest_octets h.2

end Discv5.IDSign.ARM64
