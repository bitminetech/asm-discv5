import ImportedProofs.Secp256k1Sign.EntryRISCV64
import ImportedProofs.Secp256k1Sign.Payload
import Proofs.Discv5IDVerifyRISCV64Payload
import Proofs.Discv5IDVerifyRISCV64HashReturn

namespace Discv5.IDSign.RISCV64
open Crypto.RISCV64 (CPU)
open Discv5.Hash.RISCV64 (HashReturn hashReference hashMessage)
open Discv5.IDVerify.RISCV64 (hash_message_octets)

open AES128GHASH.RV64 (octets)
set_option maxHeartbeats 2000000
set_option maxRecDepth 26000

theorem hashed {s out : CPU} {x : Input}
    (run : HashReturn s out (hashReference s))
    (selected : s.reg 13 = 0) (size : s.reg 11 = 155#64)
    (packed : Copies s.mem (s.reg 10) x) :
    octets out.mem (s.reg 12) 32 = (Crypto.Reference.digest x.preimage).toList := by
  have bytes := hash_message_octets s
  rw [size] at bytes
  have payload : (hashMessage s).bytes = x.preimage := packed.preimage bytes
  have h := run.digest
  rw [hashReference,if_pos selected] at h
  rw [← payload]
  exact digest_octets h

end Discv5.IDSign.RISCV64
