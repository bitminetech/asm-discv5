import EthLibIdentity.Networking.Discv5.Identity

namespace Discv5.DeriveKeys

open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Networking.Discv5 (NodeId SessionKeys ecdh deriveKeys)

structure Input where
  privateKey : Vector UInt8 32
  publicKey : Vector UInt8 33
  challenge : Vector UInt8 63
  initiator : NodeId
  recipient : NodeId

def Input.scalar (i : Input) := ofBytesBE i.privateKey.toList

def Input.peer (i : Input) := Point.decode ⟨i.publicKey.toArray⟩

/-- The native ECDH entry checks the peer before validating the private
scalar. Reject noncanonical scalars before constructing the field element. -/
def sharedPoint (i : Input) : Option ByteArray :=
  match i.peer with
  | .error _ => none
  | .ok q =>
    if valid : 0 < i.scalar ∧ i.scalar < Fn.modulus then
      (ecdh ⟨i.scalar, valid.2⟩ q).toOption
    else none

/-- At the handshake ABI both ECDH rejection codes mean INVALID_KEY.
The fixed-size derivation below must also be shown to succeed for every
accepted point, so a failed HKDF cannot be mistaken for a key rejection. -/
def reference (i : Input) : Option SessionKeys := do
  let secret ← sharedPoint i
  (deriveKeys secret ⟨i.challenge.toArray⟩ i.initiator i.recipient).toOption

def status (out : Option SessionKeys) : Nat := if out.isSome then 0 else 2

def encode (keys : SessionKeys) : ByteArray := keys.initiatorKey ++ keys.recipientKey

end Discv5.DeriveKeys
