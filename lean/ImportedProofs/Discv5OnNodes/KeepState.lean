import ImportedProofs.Discv5OnNodes.Wire

namespace Discv5.OnNodes
open RequestDispatch
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords recordAddress EncodedTail)
open SendMessage (Word Layout)
open OnPong (Query describe shape first field number origin location counts Decoded SameId Agrees Matches)

set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

open Arm64 (Memory)
open PacketEncode (SameBytes)
open SendMessage (offset_within offset_nat)
open SendMessage.Layout (atOffset)
variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n : Memory}
  {x : Item} {j : Nat} {u : Nat}

theorem Stable.part (h : Stable (visitLayout l i j x) m n) (v : l.Valid d)
    (layout : (visitLayout l i j x).Valid) {off size : Nat} (pos : 0 < size)
    (range : off+size ≤ 168 ∨ 200112 ≤ off ∧ off+size ≤ 238000) :
    SameBytes m n (atOffset l.stateArea off size) := by
  have fits : off+size ≤ l.stateArea.bytes := by change off+size ≤ 245392; omega
  have sub := offset_within v.state.1 fits pos
  refine ⟨sub.1,?_⟩
  intro q hit
  apply h
  apply stable_state layout (sub.2 q hit)
  · change q.toNat < l.stateArea.base.toNat+168 ∨
      l.stateArea.base.toNat+200112 ≤ q.toNat ∧ q.toNat < l.stateArea.base.toNat+238000
    rw [Crypto.Baseline.Region.Contains,offset_nat v.state.1 fits pos] at hit
    change _ ∧ q.toNat < l.stateArea.base.toNat + off + size at hit
    omega

def withUsed (d : SendMessage.Input) (u : Nat) := {d with used := u}

structure QueueAt (l : Layout) (m : Memory) (u : Nat) : Prop where
  cap : m.read64 l.actions.base = num l.actions.bytes
  offset : m.read64 (l.actions.base+8) = 24
  used : m.read64 (l.actions.base+16) = num u
  room : 24+u ≤ l.actions.bytes
  aligned : u % 8 = 0

theorem queue_at (v : l.Valid d) (data : Core m l d) : QueueAt l m d.used := by
  refine ⟨?_,data.offset,data.used,?_,v.aligned.2⟩
  · rw [v.queue]; exact data.capacity
  · rw [v.queue]; exact v.capacity

theorem QueueAt.valid (queue : QueueAt l n u) (v : l.Valid d) :
    l.Valid (withUsed d u) := by
  have fit : 24+u ≤ d.capacity := by rw [← v.queue]; exact queue.room
  exact {v with aligned := ⟨v.aligned.1,queue.aligned⟩,capacity := fit}

theorem Stable.core (h : Stable (visitLayout l i j x) m n) (v : l.Valid d)
    (layout : (visitLayout l i j x).Valid) (data : Core m l d) (queue : QueueAt l n u) :
    Core n l (withUsed d u) := by
  have src : SameBytes m n l.sourceId := h.part v layout (by decide) (.inl (by decide))
  have key : SameBytes m n l.seed := h.part v layout (by decide) (.inl (by decide))
  have ctr : SameBytes m n l.cursor := h.part v layout (by decide) (.inl (by decide))
  have word (k : Nat) (fit : k+8 ≤ 32) :
      n.read64 (l.scratch.base+BitVec.ofNat 64 k) = m.read64 (l.scratch.base+BitVec.ofNat 64 k) :=
    (h.ctx layout).word k fit
  have cap : n.read64 l.actions.base = num d.capacity := by rw [← v.queue]; exact queue.cap
  have size := word 0 (by decide)
  simp only [BitVec.add_zero] at size
  refine ⟨data.udp,(word 16 (by decide)).trans data.ptr,cap,queue.used,(word 8 (by decide)).trans data.state,
    (word 24 (by decide)).trans data.now,src.initial_bytes
      (by change d.localId.toList.length ≤ 32; simp) data.source,
    ⟨fun k => (key.octet k.val k.isLt).trans (data.random.seed k),
      (ctr.first (Nat.le_refl 8)).trans data.random.cursor⟩,
    ?_,size.trans data.size,queue.offset⟩
  intro k hk
  have stable : SameBytes m n (l.slot k) := h.part v layout (by decide) (.inr (by omega))
  obtain ⟨sl,count,secret⟩ := data.slots k hk
  exact ⟨SendMessage.slot_kept stable sl,(stable.word 104 (Nat.le_refl 112)).trans count,
    (stable.inside (d := l.writeKey k) (Layout.slot_fields v hk).2.1).initial_bytes
      (by change (d.sessions k).writeKey.toList.length ≤ 16; simp) secret⟩

end Discv5.OnNodes
