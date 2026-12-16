import ImportedProofs.Discv5SendMessage.Lookup
import ImportedProofs.Discv5SendMessage.Outcome

namespace Discv5.SendMessage
open Crypto.Baseline (Address)
open Arm64 (Memory)
open PacketEncode (Bytes SameBytes)
open Crypto.HMACSHA256 (EncodedByteList)

variable {l : Layout} {i : Input} {m n : Memory}

def tableSlot (m : Memory) (a : Address) : SessionFind.Slot :=
  ⟨m.read64 (a+64),fun k => m.read8 (a+BitVec.ofNat 64 k),
    fun k => m.read8 (a+32+BitVec.ofNat 64 k)⟩

structure Queue (m : Memory) (l : Layout) (i : Input) : Prop where
  ptr : m.read64 (l.scratch.base+16) = l.actions.base
  capacity : m.read64 l.actions.base = BitVec.ofNat 64 i.capacity
  used : m.read64 (l.actions.base+16) = BitVec.ofNat 64 i.used
  endpoint : ∀ k : Fin 32, m.read8 (l.endpoint.base + BitVec.ofNat 64 k.val) =
    SendPacket.endpointBytes i.destination i.padding k

structure Lookup (m : Memory) (l : Layout) (i : Input) : Prop where
  state : m.read64 (l.scratch.base+8) = l.state
  dst : Bytes m l.target.base i.peer.toList
  endpoint : SameField (fun k => m.read8 (l.endpoint.base + BitVec.ofNat 64 k)) i.endpointByte
  slots : ∀ k < 256, SameSlot (tableSlot m (l.slot k).base) (i.sessions k).slot

structure Generator (m : Memory) (l : Layout) (i : Input) (counter : Word) : Prop where
  seed : ∀ k : Fin 32, m.read8 (l.seed.base + BitVec.ofNat 64 k.val) = i.seed k
  cursor : m.read64 l.cursor.base = counter

structure Inputs (m : Memory) (l : Layout) (i : Input) : Prop where
  udp : i.destination.wellFormed
  queue : Queue m l i
  state : m.read64 (l.scratch.base+8) = l.state
  now : m.read64 (l.scratch.base+24) = i.now
  peer : Bytes m l.target.base i.peer.toList
  source : Bytes m l.sourceId.base i.localId.toList
  random : Generator m l i i.start
  slots : ∀ k < 256, SameSlot (tableSlot m (l.slot k).base) (i.sessions k).slot
  counter : ∀ k < 256, m.read64 ((l.slot k).base+104) = (i.sessions k).counter
  key : ∀ k < 256, Bytes m (l.writeKey k).base (i.sessions k).writeKey.toList
  message : EncodedByteList m l.plaintext.base ⟨1304,l.messageOffset,i.plaintext⟩

theorem field_endpoint (q : Queue m l i) :
    SameField (fun k => m.read8 (l.endpoint.base + BitVec.ofNat 64 k)) i.endpointByte := by
  intro k fit
  rw [Input.endpointByte,dif_pos fit]
  exact q.endpoint ⟨k,fit⟩

theorem field_identifier (data : Bytes m l.target.base i.peer.toList) :
    SameField (fun k => m.read8 (l.target.base + BitVec.ofNat 64 k)) i.idByte := by
  intro k fit
  have elem := data k (by simpa using fit)
  have bound : k < i.peer.toArray.size := by simpa using fit
  unfold Input.idByte
  rw [getElem!_pos i.peer.toArray k bound]
  exact elem

theorem table_result (view : Lookup m l i) :
    SessionFind.reference (fun k => tableSlot m (l.slot k).base)
      (fun k => m.read8 (l.target.base + BitVec.ofNat 64 k))
      (fun k => m.read8 (l.endpoint.base + BitVec.ofNat 64 k)) = selected i :=
  lookup_exact view.slots (field_identifier view.dst) view.endpoint

theorem queue_header (v : l.Valid i) (q : Queue m l i) :
    (m.read64 l.actions.base).toNat = i.capacity ∧
    (m.read64 (l.actions.base+16)).toNat = i.used := by
  have bound := v.capacityFits
  have room := v.capacity
  rw [q.capacity,q.used,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,
    Nat.mod_eq_of_lt (by omega : i.used < 2^64)]
  exact ⟨rfl,rfl⟩

end Discv5.SendMessage
