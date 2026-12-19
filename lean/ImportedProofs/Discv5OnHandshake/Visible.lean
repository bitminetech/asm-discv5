import ImportedProofs.Discv5OnHandshake.Plan
import Proofs.Discv5DeriveKeysDisclosure

namespace Discv5.OnHandshake

open EthLibIdentity.Networking.Discv5 (SessionKeys)

structure Reached (i : Input) (j : Nat) (src : Source) : Prop where
  found : (probe i).selected = some j
  resolved : resolve i = some src

structure Authenticator (i : Input) (j : Nat) (src : Source) : Prop extends Reached i j src where
  verified : IDVerify.reference (identity i j src) = .checked true

/-- Only the selected challenge and peer key enter signature verification.
    Neither the private scalar, session keys, unused header room nor
    unauthenticated plaintext are compared. -/
structure Visible (i b : Input) : Prop where
  length : i.packet.size = b.packet.size
  header : i.header.associated = b.header.associated
  recipient : i.recipient = b.recipient
  selected : (probe i).selected = (probe b).selected
  node : i.record.size = 0 → lookup i = lookup b
  challenge : ∀ j, (probe i).selected = some j → i.challenge j = b.challenge j
  peer : ∀ j src, Reached i j src → src.key i = src.key b
  verdict : ∀ j src, Authenticator i j src →
    DeriveKeys.status (DeriveKeys.reference (derivation i j)) =
      DeriveKeys.status (DeriveKeys.reference (derivation b j))
  tag : ∀ j src x y, Authenticator i j src →
    DeriveKeys.reference (derivation i j) = some x →
    DeriveKeys.reference (derivation b j) = some y →
    (authenticated i x ↔ authenticated b y)
  message : ∀ j src x y, Authenticator i j src →
    DeriveKeys.reference (derivation i j) = some x →
    DeriveKeys.reference (derivation b j) = some y →
    authenticated i x → plaintext i x = plaintext b y

variable {i b : Input} {j : Nat} {src : Source}

private theorem bytes_eq {x y : ByteArray} (h : x.data.toList = y.data.toList) : x = y := by
  cases x
  cases y
  exact congrArg ByteArray.mk (Array.toList_inj.mp h)

theorem ephemeral_slice (i : Input) :
    (i.decoded.toList.drop 160).take 33 = (ephemeral i).toList := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    simp [ephemeral]

theorem Visible.sender (v : Visible i b) (a : Decoded i) (d : Decoded b) :
    i.sender = b.sender := by
  apply Vector.toList_inj.mp
  rw [a.sender,d.sender,v.header]

theorem Visible.record (v : Visible i b) (a : Decoded i) (d : Decoded b) :
    i.record = b.record := by rw [a.record,d.record,v.header]

theorem Visible.resolve_eq (v : Visible i b) (a : Decoded i) (d : Decoded b) :
    resolve i = resolve b := by
  by_cases empty : i.record.size = 0
  · rw [absent empty,absent (show b.record.size = 0 by rw [← v.record a d,empty]),v.node empty]
  · unfold resolve
    rw [← v.record a d,if_neg empty,if_neg empty,v.sender a d]

theorem Visible.ephemeral_eq (v : Visible i b) (a : Decoded i) (d : Decoded b) :
    ephemeral i = ephemeral b := by
  apply Vector.toList_inj.mp
  rw [a.ephemeralKey,d.ephemeralKey,v.header]

theorem Visible.ephemeral_bytes (v : Visible i b) (a : Decoded i) (d : Decoded b)
    (k : Nat) (s : Source) :
    (identity i k s).ephemeralKey = (identity b k s).ephemeralKey := by
  apply bytes_eq
  simp only [identity,IDVerify.Input.ephemeralKey,ByteArray.data_extract,Array.toList_extract,
    Vector.toList_toArray,List.extract_eq_take_drop]
  exact (ephemeral_slice i).trans ((congrArg Vector.toList (v.ephemeral_eq a d)).trans
    (ephemeral_slice b).symm)

theorem Visible.signature (v : Visible i b) (a : Decoded i) (d : Decoded b)
    (k : Nat) (s : Source) :
    (identity i k s).signature = (identity b k s).signature := by
  apply bytes_eq
  simp only [identity,IDVerify.Input.signature,ByteArray.data_extract,Array.toList_extract,
    Vector.toList_toArray,List.extract_eq_take_drop]
  change (i.decoded.toList.drop 96).take 64 = (b.decoded.toList.drop 96).take 64
  rw [a.signature,d.signature,v.header]

theorem Visible.verification (v : Visible i b) (a : Decoded i) (d : Decoded b)
    (h : Reached i j src) :
    IDVerify.reference (identity i j src) = IDVerify.reference (identity b j src) := by
  have key : (identity i j src).publicKey = (identity b j src).publicKey := v.peer _ _ h
  have ch : (identity i j src).challenge = (identity b j src).challenge := v.challenge _ h.found
  have dest : (identity i j src).destination = (identity b j src).destination := v.recipient
  unfold IDVerify.reference IDVerify.Input.decodedKey IDVerify.Input.lowS
  rw [key,ch,dest,v.signature a d,v.ephemeral_bytes a d]

theorem Visible.derivation_public (v : Visible i b) (a : Decoded i) (d : Decoded b)
    (h : Authenticator i j src) :
    DeriveKeys.Disclosure (derivation i j) (derivation b j) :=
  ⟨v.ephemeral_eq a d,v.verdict _ _ h⟩

end Discv5.OnHandshake
