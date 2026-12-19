import ImportedProofs.Secp256k1Sign.Bridge
import ImportedProofs.Discv5HashARM64.Reference
import Proofs.Discv5RecordBuild

namespace Discv5.RecordBuild

open EthLib.Networking.Enr
open EthLib.Serialization.Rlp (encode)
open EthLib.Cryptography.Hash.Keccak (keccak256)
open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Cryptography.Secp256k1.Ecdsa
open Discv5.Imported.Secp256k1Sign (evaluate evaluate_sign finish normalize)

set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

def digest (x : Input) : Vector UInt8 32 := keccak256 (pack (content x))

def signRecord (x : Input) (d : Fn) : Except Secp256k1Error ByteArray :=
  IDSign.encode (Ecdsa.sign d (digest x))

theorem hash_ready (x : Input) (early : (payload x).length ≤ 233) :
    (pack (content x)).size ≤ Hash.capacity ∧
    (Hash.stackInput (pack (content x))).WellFormed ∧
    Hash.reference 1#64 (pack (content x)) = (0, digest x) := by
  have fits : (pack (content x)).size ≤ Hash.capacity := by
    rw [pack_size,content,wrap,List.length_append,Hash.capacity]
    have h := RLPHeader.reference_bound (BitVec.ofNat 64 (payload x).length) 0xc0#64
    omega
  exact ⟨fits,Hash.stackInput_wellFormed _ fits,Hash.reference_keccak _ _ (by decide)⟩

theorem signature_exact (x : Input) (d : Fn) (valid : d ≠ 0) :
    let hash := (Hash.reference 1#64 (pack (content x))).2
    IDSign.encode (normalize (finish (evaluate d (Fin.ofNat _ (hashToInt hash))
      MAX_NONCES (nonceSeed d hash) none))) = signRecord x d := by
  dsimp only
  rw [evaluate_sign _ _ valid,Hash.reference_keccak _ _ (by decide)]
  rfl

def unpack (bytes : ByteArray) : Bytes := bytes.data.toList.map UInt8.toBitVec

theorem signed_record (x : Input) (ok : x.Valid) (d : Fn) (sig : ByteArray)
    (success : signRecord x d = .ok sig) :
    encode (x.record sig).content = .ok (pack (content x)) ∧
    IDSign.encode (Ecdsa.sign d (keccak256 (pack (content x)))) = .ok sig ∧
    sig.size = 64 ∧
    (x.record sig).encode = .ok (pack (signed x (unpack sig))) ∧
    ((pack (signed x (unpack sig))).size ≤ MAX_RECORD_SIZE ↔ (payload x).length ≤ 231) := by
  have len : sig.size = 64 := IDSign.encode_size success
  have count : (unpack sig).length = 64 := by
    rw [unpack,List.length_map,Array.length_toList]
    exact len
  have same : pack (unpack sig) = sig := by
    apply ByteArray.ext
    simp [pack,unpack,List.map_map,Function.comp_def]
  have serialized := signed_ethlib x ok (unpack sig) count
  rw [same] at serialized
  exact ⟨content_ethlib _ ok _,success,len,serialized,by
    rw [pack_size]; exact fits_record _ ok _ count⟩

end Discv5.RecordBuild
