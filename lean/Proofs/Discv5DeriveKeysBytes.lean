import Proofs.Discv5DeriveKeysOctets
import ImportedProofs.Secp256k1PublicKey.ARM64.Output

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open AES128GHASH.RV64 (octets)
open Imported.Secp256k1PublicKey (private_bytes_eq)
open Imported.Secp256k1PublicKey.ARM64 (compressedAt)

theorem compressed_octets (m : Memory) (p : BitVec 64) :
    compressedAt m p = octets m p 33 := by
  have one : (octets m p 33).take 1 = [UInt8.ofBitVec (m.read8 p)] := by
    rw [IDVerify.octets_take m p 33 1 (by decide)]
    simp [octets, List.range_succ]
  have rest : (octets m p 33).drop 1 = octets m (p + 1#64) 32 := IDVerify.octets_drop m p 33 1
  have both := List.take_append_drop 1 (octets m p 33)
  rw [one, rest] at both
  rw [compressedAt, private_bytes_eq]
  exact both

end Discv5.DeriveKeys
