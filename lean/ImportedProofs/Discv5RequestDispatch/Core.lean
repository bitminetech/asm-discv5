import ImportedProofs.Discv5RequestDispatch.Read
import ImportedProofs.Discv5NodesPack.Restart

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

/-- The transport fields shared by all requests. Peer bytes are supplied
    separately by the selected record, which may change at each iteration. -/
structure Core (m : Memory) (l : Layout) (i : Input) : Prop where
  udp : i.destination.wellFormed
  ptr : m.read64 (l.scratch.base+16) = l.actions.base
  capacity : m.read64 l.actions.base = BitVec.ofNat 64 i.capacity
  used : m.read64 (l.actions.base+16) = BitVec.ofNat 64 i.used
  state : m.read64 (l.scratch.base+8) = l.state
  now : m.read64 (l.scratch.base+24) = i.now
  source : Bytes m l.sourceId.base i.localId.toList
  random : Generator m l i i.start
  slots : ∀ k < 256, SlotValue l m k (i.sessions k)
  size : m.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes
  offset : m.read64 (l.actions.base+8) = 24

structure Node (m : Memory) (q : Word) (i : Input) : Prop where
  peer : Bytes m q i.peer.toList
  endpoint : ∀ k : Fin 32, m.read8 (q+72+BitVec.ofNat 64 k.val) =
    SendPacket.endpointBytes i.destination i.padding k

def record (l : Layout) (j : Nat) := atOffset l.stateArea (233136+152*j) 152
def selectSlot (l : Layout) (j : Fin 32) := {l with origin := .request j}

variable {l : Layout} {i : Input} {m n : Memory} {j : Fin 32}

theorem selected_valid (v : l.Valid i) (j : Fin 32) : (selectSlot l j).Valid i :=
  {v with}

theorem record_target (o : l.origin = .request j) :
    l.target.base = (record l j.val).base := by
  rw [Layout.target,o]
  rfl

theorem record_endpoint (o : l.origin = .request j) :
    l.endpoint.base = (record l j.val).base + 72 := by
  simp only [Layout.endpoint,o,record,atOffset,BitVec.ofNat_add,BitVec.add_assoc]
  rfl

theorem Core.before (data : Core m l i) (o : l.origin = .request j)
    (node : Node m (record l j.val).base i) : Reply.Before m l i := by
  refine ⟨data.udp,⟨data.ptr,data.capacity,data.used,?_⟩,data.state,data.now,?_,data.source,data.random,
    fun k h => (data.slots k h).1,fun k h => (data.slots k h).2.1,fun k h => (data.slots k h).2.2,
    data.size,data.offset⟩
  · rw [record_endpoint o]
    exact node.endpoint
  · rw [record_target o]
    exact node.peer

theorem core_of_before (d : Reply.Before m l i) : Core m l i :=
  ⟨d.udp,d.queue.ptr,d.queue.capacity,d.queue.used,d.state,d.now,d.source,d.random,
    fun k h => ⟨d.slots k h,d.counter k h,d.key k h⟩,d.size,d.offset⟩

theorem Core.select (d : Core m l i) (j : Fin 32) : Core m (selectSlot l j) i :=
  ⟨d.udp,d.ptr,d.capacity,d.used,d.state,d.now,d.source,⟨d.random.seed,d.random.cursor⟩,d.slots,d.size,d.offset⟩

theorem Core.erase (d : Core m (selectSlot l j) i) : Core m l i :=
  ⟨d.udp,d.ptr,d.capacity,d.used,d.state,d.now,d.source,⟨d.random.seed,d.random.cursor⟩,d.slots,d.size,d.offset⟩

theorem Core.packet (d : Core m l i) (w : Wire) : Core m l (w.packet i) :=
  ⟨d.udp,d.ptr,d.capacity,d.used,d.state,d.now,d.source,⟨d.random.seed,d.random.cursor⟩,
    d.slots,d.size,d.offset⟩

theorem Core.after_send (v : l.Valid i) (data : Reply.Before m l i)
    (out : Functional l i m n) (pre : SameBytes m n (workPrefix l)) : Core n l (after i) := by
  obtain ⟨_,_,header,used⟩ := NodesPack.queue_next v out
  have stateSize : l.stateArea.bytes = 245392 := rfl
  have source : SameBytes m n l.sourceId :=
    NodesPack.session_frame v out.state (offset_within v.state.1 (by omega) (by decide))
      (offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide))
      (offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide))
  have seed := Layout.seed_regions v
  have random : SameBytes m n l.seed := NodesPack.session_frame v out.state seed.1 seed.2.1 seed.2.2
  have address (k : Nat) (room : k+8 ≤ 208) :
      n.read64 (l.scratch.base+BitVec.ofNat 64 k) = m.read64 (l.scratch.base+BitVec.ofNat 64 k) :=
    (work_field pre room).first (Nat.le_refl 8)
  have zero := address 0 (by decide)
  simp only [BitVec.add_zero] at zero
  have cap := header.first (by change 8 ≤ 16; decide)
  have offs := header.word 8 (Nat.le_refl 16)
  simp only [atOffset,BitVec.add_zero] at cap offs
  exact ⟨data.udp,(address 16 (by decide)).trans data.queue.ptr,cap.trans data.queue.capacity,
    used data.queue.used,(address 8 (by decide)).trans data.state,(address 24 (by decide)).trans data.now,
    source.initial_bytes (by change i.localId.toList.length ≤ 32; simp) data.source,
    ⟨fun k => (random.octet k.val k.isLt).trans (data.random.seed k),out.state.cursor⟩,
    fun k h => NodesPack.next_slot v h data out,zero.trans data.size,offs.trans data.offset⟩

end Discv5.RequestDispatch
