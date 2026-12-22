import ImportedProofs.Secp256k1Sign.WhoCopy
import ImportedProofs.Secp256k1Sign.SupplierResult

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
open AES128GHASH.RV64 (octets)

set_option maxHeartbeats 950000
set_option maxRecDepth 30000
attribute [local irreducible] publicKey ephemeral IDSign.reference DeriveKeys.reference

variable {i k : Input} {j : Nat} {m n : Memory} {u v : Vector UInt8 33}

def signature (i : Input) : Address := i.layout.scratch.base + 1296

/-- The ID signer releases a status only when the draw and the key
derivation succeeded. The signature and both private keys may differ. -/
structure SigningPublic (i k : Input) : Prop extends HandshakePublic i k where
  code : ∀ j, waiting i = some j → ∀ u v, publicKey (ephemeral i) = some u →
    publicKey (ephemeral k) = some v → (DeriveKeys.reference (derivation i j)).isSome = true →
    status (IDSign.reference (signing i u)) = status (IDSign.reference (signing k v))

structure SignData (i : Input) (j : Nat) (u : Vector UInt8 33) (m : Memory) : Prop where
  key : PacketEncode.Bytes m i.layout.state (read i i.layout.state 32).toList
  challenge : PacketEncode.Bytes m (i.layout.scratch.base + 688) (OnWhoareyou.challenge i).toList
  point : PacketEncode.Bytes m (i.layout.scratch.base + 13128) u.toList
  peer : PacketEncode.Bytes m (request i j) i.send.peer.toList

private theorem list_eq {len : Nat} {a b : Vector UInt8 len} (h : a.toList = b.toList) :
    a = b := Vector.toArray_inj.mp (Array.toList_inj.mp h)

theorem SignData.input (data : SignData i j u m) {arg : IDSign.Input}
    (key : arg.privateKey.toList = octets m i.layout.state 32)
    (salt : arg.challenge.toList = octets m (i.layout.scratch.base + 688) 63)
    (point : arg.ephemeralKey.toList = octets m (i.layout.scratch.base + 13128) 33)
    (peer : arg.destination.toList = octets m (request i j) 32) :
    arg = signing i u := by
  have a := list_eq (key.trans (octets_iff.mpr data.key))
  have b := list_eq (salt.trans (octets_iff.mpr data.challenge))
  have c := list_eq (point.trans (octets_iff.mpr data.point))
  have d := list_eq (peer.trans (octets_iff.mpr data.peer))
  cases arg
  unfold signing
  congr 1

structure Signed (i : Input) (u : Vector UInt8 33) (before after : Memory) (rc : Address) : Prop where
  code : rc = BitVec.ofNat 64 (status (IDSign.reference (signing i u)))
  failure : (IDSign.reference (signing i u)).toOption = none → ∀ b : Fin 64,
    after.read8 (signature i + BitVec.ofNat 64 b.val) = before.read8 (signature i + BitVec.ofNat 64 b.val)
  success : ∀ bytes, IDSign.reference (signing i u) = .ok bytes → bytes.size = 64 ∧
    ∀ b : Fin bytes.size, after.read8 (signature i + BitVec.ofNat 64 b.val) = bytes[b.val].toBitVec

private theorem status_zero (r : Except EthLibIdentity.Cryptography.Secp256k1.Secp256k1Error ByteArray) :
    BitVec.ofNat 64 (status r) = 0 ↔ r.isOk = true := by
  cases r with
  | ok => exact iff_of_true rfl rfl
  | error e => cases e <;> simp (config := {decide := true}) [status,Except.isOk,Except.toBool]

theorem Signed.ok {rc} (h : Signed i u m n rc) :
    rc = 0 ↔ (IDSign.reference (signing i u)).isOk = true := by
  rw [h.code,status_zero]

theorem Signed.bytes {rc sig} (h : Signed i u m n rc)
    (ok : IDSign.reference (signing i u) = .ok sig) :
    sig.size = 64 ∧ PacketEncode.Bytes n (signature i) sig.data.toList := by
  obtain ⟨size,eq⟩ := h.success sig ok
  refine ⟨size,?_⟩
  intro b hb
  have lt : b < sig.size := by simpa using hb
  simpa only [Array.getElem_toList] using eq ⟨b,lt⟩

end Discv5.OnWhoareyou
