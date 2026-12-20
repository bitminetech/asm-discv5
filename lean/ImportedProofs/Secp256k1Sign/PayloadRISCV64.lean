import Proofs.Discv5IDVerifyOctets
import ImportedProofs.Secp256k1Sign.HashCallRISCV64

namespace Discv5.IDSign.RISCV64

open Crypto.RISCV64
open AES128GHASH.RV64 (octets)
open Discv5.Hash.RISCV64 (hashMessage rawBytes)

private theorem octets_append (m : Arm64.Memory) (p : Addr) (n k : Nat) :
    octets m p (n + k) = octets m p n ++ octets m (p + BitVec.ofNat 64 n) k := by
  simp only [octets, List.range_add, List.map_append, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, BitVec.ofNat_add, BitVec.add_assoc]

theorem hash_message_octets (s : CPU) :
    (hashMessage s).bytes.data.toList = octets s.mem (s.reg 10) (s.reg 11).toNat := by
  apply List.ext_getElem
  · simp [hashMessage, rawBytes, octets]
  · intro i hi hj
    simp [hashMessage, rawBytes, octets]

theorem preimage_at_hash (s : CPU) (input : Input)
    (count : s.reg 11 = 155#64)
    (domain : octets s.mem (s.reg 10) 27 = "discovery v5 identity proof".toUTF8.data.toList)
    (challenge : octets s.mem (s.reg 10 + 27#64) 63 = input.challenge.toList)
    (ephemeral : octets s.mem (s.reg 10 + 90#64) 33 = input.ephemeralKey.toList)
    (destination : octets s.mem (s.reg 10 + 123#64) 32 = input.destination.toList) :
    (hashMessage s).bytes = input.preimage := by
  have bytes := hash_message_octets s
  rw [count] at bytes
  change (hashMessage s).bytes.data.toList = octets s.mem (s.reg 10) 155 at bytes
  rw [show 155 = 123 + 32 by decide, octets_append,
    show 123 = 90 + 33 by decide, octets_append,
    show 90 = 27 + 63 by decide, octets_append] at bytes
  change (hashMessage s).bytes.data.toList =
    ((octets s.mem (s.reg 10) 27 ++ octets s.mem (s.reg 10 + 27#64) 63) ++
      octets s.mem (s.reg 10 + 90#64) 33) ++ octets s.mem (s.reg 10 + 123#64) 32 at bytes
  rw [domain, challenge, ephemeral, destination] at bytes
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa [Input.preimage, ByteArray.data_append, Vector.toList] using bytes

end Discv5.IDSign.RISCV64
