import Proofs.Discv5DeriveKeysArithmetic
import Proofs.Discv5IDVerifyOctets
import ImportedProofs.Secp256k1PublicKey.ARM64.Output

namespace Discv5.DeriveKeys

open Arm64 (Memory)
open AES128GHASH.RV64 (octets)
open Crypto.Kzg.FrFromDigest (digestWords)
open EthLibIdentity.Cryptography.Secp256k1 (ofBytesBE)
open Imported.Secp256k1PublicKey (private_bytes_eq)
open Imported.Secp256k1PublicKey.ARM64 (compressedAt)

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

theorem scalar_octets {m : Memory} {p : BitVec 64} {i : Input}
    (key : octets m p 32 = i.privateKey.toList) :
    (digestWords m p).value = i.scalar := by
  rw [← IDVerify.readBigEndian_words, key]
  rfl

theorem peer_octets {m : Memory} {p : BitVec 64} {i : Input}
    (key : octets m p 33 = i.publicKey.toList) :
    (m.read8 p).toNat = (i.publicKey.toList.headD 0).toNat ∧
    ofBytesBE (octets m (p + 1#64) 32) = ofBytesBE i.publicKey.toList.tail := by
  have head : ((octets m p 33).headD 0).toNat = (m.read8 p).toNat := IDVerify.octets_head m p 32
  have tail : (octets m p 33).drop 1 = octets m (p + 1#64) 32 := IDVerify.octets_drop m p 33 1
  rw [key] at head tail
  exact ⟨head.symm, congrArg ofBytesBE (tail.symm.trans (by cases i.publicKey.toList <;> rfl))⟩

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

def secretAt (m : Memory) (p : BitVec 64) : ByteArray := ⟨(octets m p 33).toArray⟩

theorem secret_size (m : Memory) (p : BitVec 64) : (secretAt m p).size = 33 := by
  simp [secretAt, ByteArray.size, octets]

/-- A rejected call ignores the contents of the secret buffer. A successful
call uses precisely the 33 bytes passed on to HKDF-Extract. -/
theorem child_result {i : Input} {secret : ByteArray}
    (answer : sharedPoint i = if ecdhStatus i = 0 then some secret else none) :
    ECDH i (ecdhStatus i) (if ecdhStatus i = 0 then some secret else none) := by
  obtain ⟨code, out, run⟩ := ecdh_total i
  rw [← answer, run.agrees.1, ← run.status_eq]
  exact run

theorem derived_octets {i : Input} {secret : ByteArray}
    (answer : sharedPoint i = if ecdhStatus i = 0 then some secret else none) :
    status (reference i) = (if ecdhStatus i = 0 then 0 else 2) ∧
      (reference i).map encode =
        (if ecdhStatus i = 0 then some (material i secret) else none) := by
  obtain ⟨_, result, bytes⟩ := linked_reference (child_result answer)
  refine ⟨result, ?_⟩
  rw [bytes]
  split <;> rfl

end Discv5.DeriveKeys
