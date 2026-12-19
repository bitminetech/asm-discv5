import EthLibIdentity.Networking.Discv5.Identity

namespace Discv5.IDSign
open EthLibIdentity.Cryptography.Secp256k1
open EthLibIdentity.Networking.Discv5 (NodeId idSign idSignatureHash)

structure Input where
  privateKey : Vector UInt8 32
  challenge : Vector UInt8 63
  ephemeralKey : Vector UInt8 33
  destination : NodeId

def Input.scalar (x : Input) := ofBytesBE x.privateKey.toList

def Input.preimage (x : Input) : ByteArray :=
  "discovery v5 identity proof".toUTF8 ++ ⟨x.challenge.toArray⟩ ++
    ⟨x.ephemeralKey.toArray⟩ ++ ⟨x.destination.toArray⟩

def Input.digest (x : Input) : Vector UInt8 32 :=
  idSignatureHash ⟨x.challenge.toArray⟩ ⟨x.ephemeralKey.toArray⟩ x.destination

/-- Reject a noncanonical scalar before field conversion. Retain each
    signing failure from the pinned identity specification. -/
def reference (x : Input) : Except Secp256k1Error ByteArray :=
  if h : x.scalar < Fn.modulus then
    idSign ⟨x.scalar,h⟩ ⟨x.challenge.toArray⟩ ⟨x.ephemeralKey.toArray⟩ x.destination
  else .error .scalarOutOfRange

theorem preimage_size (x : Input) : x.preimage.size = 155 := by
  rw [Input.preimage,ByteArray.size_append,ByteArray.size_append,ByteArray.size_append]
  simp only [ByteArray.size,Vector.size_toArray]
  decide +kernel

theorem invalid (x : Input) (h : Fn.modulus ≤ x.scalar) :
    reference x = .error .scalarOutOfRange := by
  rw [reference,dif_neg (Nat.not_lt.mpr h)]

theorem zero (x : Input) (h : x.scalar = 0) : reference x = .error .zeroPrivateKey := by
  have lt : x.scalar < Fn.modulus := by rw [h]; decide +kernel
  have eq : (⟨x.scalar,lt⟩ : Fn) = 0 := Fin.ext h
  rw [reference,dif_pos lt,eq,idSign,Ecdsa.sign,if_pos rfl]
  rfl

end Discv5.IDSign
