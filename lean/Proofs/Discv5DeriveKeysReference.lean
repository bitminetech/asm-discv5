import Proofs.Discv5DeriveKeysPoint
import Proofs.Discv5DeriveKeysHKDF

namespace Discv5.DeriveKeys

open Discv5.Imported
open Secp256k1PublicKey (encodeCoordinates validScalar compressed_length)
open Secp256k1PointMul (scalarMul)
open Crypto.Reference
open EthLib.Cryptography.Hash
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 350000
set_option maxRecDepth 12000

/-- The three linked ECDH outcomes, with no secret supplied on rejection. -/
inductive ECDH (i : Input) : Nat → Option ByteArray → Prop
  | invalidPeer (bad : i.lift = none) : ECDH i 5 none
  | invalidScalar {p} (lift : i.lift = some p) (bad : ¬ validScalar i.scalar) : ECDH i 4 none
  | success {p x y} (lift : i.lift = some p) (valid : validScalar i.scalar)
      (mul : scalarMul (IDVerify.liftedAffine p) i.scalar = some (x, y)) :
      ECDH i 0 (some ⟨(encodeCoordinates x.val y.val).toArray⟩)

theorem ecdh_total (i : Input) : ∃ code secret, ECDH i code secret := by
  cases lift : i.lift with
  | none => exact ⟨_, _, .invalidPeer lift⟩
  | some p =>
    by_cases valid : validScalar i.scalar
    · obtain ⟨x, y, mul, _⟩ := accepted lift valid
      exact ⟨_, _, .success lift valid mul⟩
    · exact ⟨_, _, .invalidScalar lift valid⟩

theorem ECDH.agrees {i code secret} (h : ECDH i code secret) :
    sharedPoint i = secret ∧ (code = 0 ↔ secret.isSome = true) ∧
      ∀ s, secret = some s → s.size = 33 := by
  cases h with
  | invalidPeer bad => simp [reject_peer bad]
  | invalidScalar _ bad => simp [reject_scalar bad]
  | success lift valid mul =>
    obtain ⟨x, y, product, eq⟩ := accepted lift valid
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (product.symm.trans mul))
    refine ⟨eq, by simp, ?_⟩
    rintro s eq
    cases eq
    simp only [ByteArray.size, List.size_toArray, compressed_length]

def salt (i : Input) : ByteList := ⟨88, 24, ⟨i.challenge.toArray⟩⟩
def ikm (secret : ByteArray) : ByteList := ⟨64, 24, secret⟩
def keyList (i : Input) (secret : ByteArray) : ByteList := ⟨56, 24, prk i secret⟩
def context (i : Input) : ByteList := ⟨120, 24, info i.initiator i.recipient⟩

/-- The wrapper does not branch on the HKDF return values. Check the actual
descriptors, scratch capacities and returned payloads for both calls. -/
theorem descriptors (i : Input) (secret : ByteArray) (len : secret.size = 33) :
    (salt i).WellFormed ∧ (ikm secret).WellFormed ∧
    (keyList i secret).WellFormed ∧ (context i).WellFormed ∧
    (⟨56, 24, material i secret⟩ : ByteList).WellFormed ∧
    hmacScratchRequired (ikm secret) = 129 ∧ hkdfExpandScratchRequired (context i) = 219 ∧
    hkdfExpandOutputRequired 32 = 56 := by
  have challenge : (ByteArray.mk i.challenge.toArray).size = 63 := i.challenge.size_toArray
  simp only [salt, ikm, keyList, context, ByteList.WellFormed, hmacScratchRequired,
    hkdfExpandScratchRequired, hkdfExpandOutputRequired, challenge, len, prk_size,
    info_size, material_size]
  decide +kernel

theorem extract_ok (i : Input) (secret : ByteArray) (len : secret.size = 33) :
    ∃ mac scratch, hkdfExtract (salt i) (ikm secret) 136 = .ok mac scratch ∧
      EthLib.Base.packBytes mac = prk i secret := by
  have room : hmacScratchRequired (ikm secret) ≤ 136 := by
    rw [hmacScratchRequired, ikm]
    simp [len]
  exact ⟨_, _, hkdfExtract_success _ _ _ room, hkdfExtract_ethlib _ _⟩

theorem expand_ok (i : Input) (secret : ByteArray) :
    hkdfExpand (keyList i secret) (context i) 32 224 56 = .ok ⟨56, 24, material i secret⟩ := by
  have room : ¬ (224 < hkdfExpandScratchRequired (context i) ∨ 56 < hkdfExpandOutputRequired 32) := by
    simp [hkdfExpandScratchRequired, context, info_size, hkdfExpandOutputRequired]
  rw [hkdfExpand, if_neg (by decide +kernel), if_neg room]
  rfl

theorem linked_reference {i code secret} (h : ECDH i code secret) :
    reference i = secret.map (fun s => splitKeys (material i s)) ∧
    status (reference i) = (if code = 0 then 0 else 2) ∧
    (reference i).map encode = secret.map (material i) := by
  obtain ⟨point, ok, len⟩ := h.agrees
  rw [reference, point]
  cases secret with
  | none =>
    have nz : code ≠ 0 := by simpa using ok
    simp [nz, status]
  | some s =>
    have zero : code = 0 := ok.mpr rfl
    simp only [Option.bind_eq_bind, Option.bind, derive_agrees i s (len s rfl),
      Except.toOption, Option.map_some, encode_split _ (material_size i s), zero]
    simp [status]

end Discv5.DeriveKeys
