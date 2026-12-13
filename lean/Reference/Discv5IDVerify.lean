import EthLibIdentity.Networking.Discv5.Identity
import ImportedProofs.Secp256k1Verify.Reference

namespace Discv5.IDVerify

open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Networking.Discv5 (NodeId idSignatureHash idVerify)
open Discv5.Imported.Secp256k1Verify (Result)

structure Input where
  publicKey : Vector UInt8 33
  challenge : Vector UInt8 63
  header : Vector UInt8 1064
  destination : NodeId

def Input.signature (input : Input) : ByteArray :=
  (⟨input.header.toArray⟩ : ByteArray).extract 96 160

def Input.ephemeralKey (input : Input) : ByteArray :=
  (⟨input.header.toArray⟩ : ByteArray).extract 160 193

def Input.decodedKey (input : Input) : Except Secp256k1Error Point :=
  Point.decode ⟨input.publicKey.toArray⟩

def Input.lowS (input : Input) : Bool :=
  Ecdsa.isLowS (ofBytesBE (input.signature.data.toList.drop 32))

def Input.digest (input : Input) : Vector UInt8 32 :=
  idSignatureHash ⟨input.challenge.toArray⟩ input.ephemeralKey input.destination

/-- The handshake ABI reports invalid static keys as a status. A decoded key
produces a Boolean verifier result, subject to the linked verifier's low-S rule. -/
def reference (input : Input) : Result :=
  match input.decodedKey with
  | .error _ => .invalidKey
  | .ok key => .checked (input.lowS &&
      idVerify key ⟨input.challenge.toArray⟩ input.ephemeralKey input.destination input.signature)

def status : Result → Nat
  | .invalidKey => 2
  | .checked _ => 0

theorem signature_size (input : Input) : input.signature.size = 64 := by
  simp [Input.signature, ByteArray.size]

theorem ephemeralKey_size (input : Input) : input.ephemeralKey.size = 33 := by
  simp [Input.ephemeralKey, ByteArray.size]

theorem invalid_key {input : Input} {err : Secp256k1Error}
    (bad : input.decodedKey = .error err) : reference input = .invalidKey := by
  simp [reference, bad]

theorem high_s {input : Input} {key : Point}
    (validKey : input.decodedKey = .ok key) (high : input.lowS = false) :
    reference input = .checked false := by
  simp [reference, validKey, high]

theorem low_s {input : Input} {key : Point}
    (validKey : input.decodedKey = .ok key) (low : input.lowS = true) :
    reference input = .checked
      (idVerify key ⟨input.challenge.toArray⟩ input.ephemeralKey input.destination input.signature) := by
  simp [reference, validKey, low]

end Discv5.IDVerify
