import ImportedProofs.Discv5NodesPack.SlotsNext

namespace Discv5.NodesPack
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)

set_option maxRecDepth 22000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {m n : Memory}

theorem before_after (v : l.Valid i) (origin : l.origin = .reply)
    (data : Reply.Before m l i) (out : Functional l i m n)
    (pre : SameBytes m n (workPrefix l)) : Reply.Before n l (after i) := by
  obtain ⟨_,_,header,used⟩ := queue_next v out
  have stateSize : l.stateArea.bytes = 245392 := rfl
  have source : SameBytes m n l.sourceId :=
    session_frame v out.state (offset_within v.state.1 (by omega) (by decide))
      (offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide))
      (offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide))
  have seed := Layout.seed_regions v
  have random : SameBytes m n l.seed := session_frame v out.state seed.1 seed.2.1 seed.2.2
  have address (k : Nat) (room : k+8 ≤ 208) :
      n.read64 (l.scratch.base+BitVec.ofNat 64 k) = m.read64 (l.scratch.base+BitVec.ofNat 64 k) :=
    (work_field pre room).first (Nat.le_refl 8)
  have zero := address 0 (by decide)
  simp only [BitVec.add_zero] at zero
  have cap := header.first (by change 8 ≤ 16; decide)
  have offs := header.word 8 (Nat.le_refl 16)
  simp only [atOffset,BitVec.add_zero] at cap offs
  have dst : SameBytes m n l.target := by
    rw [Layout.target,origin]
    exact work_field pre (by decide)
  have ep : SameBytes m n l.endpoint := by
    rw [Layout.endpoint,origin]
    exact work_field pre (by decide)
  have len : l.endpoint.bytes = 32 := by rw [Layout.endpoint,origin]; rfl
  refine ⟨data.udp,⟨(address 16 (by decide)).trans data.queue.ptr,cap.trans data.queue.capacity,
    used data.queue.used,fun k => (ep.octet k.val (by rw [len]; exact k.isLt)).trans (data.queue.endpoint k)⟩,
    (address 8 (by decide)).trans data.state,(address 24 (by decide)).trans data.now,
    dst.initial_bytes ?_ data.peer,source.initial_bytes ?_ data.source,
    ⟨fun k => (random.octet k.val k.isLt).trans (data.random.seed k),out.state.cursor⟩,
    fun k h => (next_slot v h data out).1,fun k h => (next_slot v h data out).2.1,
    fun k h => (next_slot v h data out).2.2,zero.trans data.size,offs.trans data.offset⟩
  · change i.peer.toList.length ≤ l.target.bytes
    rw [Layout.target,origin]
    change i.peer.toList.length ≤ 32
    simp
  · change i.localId.toList.length ≤ 32
    simp

theorem valid_after (v : l.Valid i) (out : Functional l i m n) : l.Valid (after i) := by
  obtain ⟨aligned,room,_⟩ := queue_next v out
  exact { v with aligned := ⟨v.aligned.1,aligned⟩, capacity := room }

end Discv5.NodesPack
