import ImportedProofs.Secp256k1Sign.WhoKeyBytes
import Proofs.Discv5DeriveKeysDisclosure

namespace Discv5.OnWhoareyou

open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open AES128GHASH.RV64 (octets)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

set_option maxHeartbeats 550000
set_option maxRecDepth 25000
attribute [local irreducible] publicKey ephemeral DeriveKeys.reference

def keyBuffers (i : Input) (j : Nat) : DeriveKeys.Buffers :=
  ⟨i.layout.scratch.base + 13096, request i j + 32, i.layout.scratch.base + 688,
    i.layout.scratch.base + 11016, i.layout.scratch.base + 13064⟩

variable {i k : Input} {j : Nat} {m n : Memory} {rc : Address}

/-- The two copies concatenate node IDs. The peer key and challenge are borrowed
from the matched request and incoming packet throughout these copies. -/
structure Material (i : Input) (j : Nat) (m : Memory) : Prop where
  scalar : PacketEncode.Bytes m (keyBuffers i j).scalar (ephemeral i).toList
  peer : ∀ b < 33, m.read8 ((keyBuffers i j).peer + BitVec.ofNat 64 b) =
    i.mem.read8 (request i j + 32 + BitVec.ofNat 64 b)
  challenge : ∀ b < 63, m.read8 ((keyBuffers i j).challenge + BitVec.ofNat 64 b) =
    i.mem.read8 (i.layout.scratch.base + 688 + BitVec.ofNat 64 b)
  localId : PacketEncode.Bytes m (keyBuffers i j).ids i.send.localId.toList
  remoteId : PacketEncode.Bytes m ((keyBuffers i j).ids + 32#64) i.send.peer.toList

private theorem vector_eq {p : Address} {size : Nat} {v : Vector UInt8 size}
    (bytes : PacketEncode.Bytes m p v.toList) : DeriveKeys.vectorAt m p size = v := by
  apply Vector.toArray_inj.mp
  apply Array.toList_inj.mp
  change (octets m p size).toArray.toList = v.toList
  rw [List.toList_toArray,octets_iff.mpr bytes]

theorem read_bytes {p q : Address} {len : Nat}
    (h : ∀ b < len, m.read8 (p + BitVec.ofNat 64 b) = i.mem.read8 (q + BitVec.ofNat 64 b)) :
    PacketEncode.Bytes m p (read i q len).toList := by
  intro b hb
  have inside : b < len := by simpa only [Vector.length_toList] using hb
  rw [h b inside]
  simp only [Vector.getElem_toList,read,Vector.getElem_ofFn,UInt8.toBitVec_ofBitVec]

theorem Material.input (a : Material i j m) :
    (keyBuffers i j).input m = derivation i j := by
  have peer := read_bytes (i := i) a.peer
  have salt : PacketEncode.Bytes m (keyBuffers i j).challenge (OnWhoareyou.challenge i).toList :=
    read_bytes (i := i) a.challenge
  unfold DeriveKeys.Buffers.input derivation
  simp only [vector_eq a.scalar,vector_eq peer,vector_eq salt,vector_eq a.localId,vector_eq a.remoteId]

theorem SearchPublic.buffers (pub : SearchPublic i k) (j : Nat) :
    keyBuffers i j = keyBuffers k j := by
  have slot : request i j = request k j := by
    change i.layout.state + BitVec.ofNat 64 (233136 + 152*j) =
      k.layout.state + BitVec.ofNat 64 (233136 + 152*j)
    rw [pub.state]
  rw [keyBuffers,keyBuffers,pub.context,slot]

structure HandshakePublic (i k : Input) : Prop extends ControlPublic i k where
  peer : ∀ j, waiting i = some j → (publicKey (ephemeral i)).isSome = true →
    (derivation i j).publicKey = (derivation k j).publicKey

theorem HandshakePublic.disclosure (h : HandshakePublic i k) (w : waiting i = some j)
    (ok : (publicKey (ephemeral i)).isSome = true) :
    DeriveKeys.Disclosure (derivation i j) (derivation k j) := by
  refine ⟨h.peer j w ok,?_⟩
  rw [DeriveKeys.status,DeriveKeys.status,h.derived j w ok]

structure Derived (i : Input) (j : Nat) (m : Memory) (rc : Address) : Prop where
  status : rc = BitVec.ofNat 64 (DeriveKeys.status (DeriveKeys.reference (derivation i j)))
  encoded : ∀ keys : SessionKeys, DeriveKeys.reference (derivation i j) = some keys →
    octets m (keyBuffers i j).keys 32 = (DeriveKeys.encode keys).data.toList

theorem Material.outcome (a : Material i j m) {stack : Region}
    (r : DeriveKeys.Outcome (keyBuffers i j) stack m n rc) : Derived i j n rc := by
  refine ⟨r.result.trans (by rw [a.input]),?_⟩
  intro keys ok
  apply r.bytes
  rw [a.input,ok]
  rfl

theorem Derived.valid (h : Derived i j m rc) :
    rc = 0 ↔ (DeriveKeys.reference (derivation i j)).isSome = true := by
  rw [h.status,DeriveKeys.status]
  split <;> simp_all

end Discv5.OnWhoareyou
