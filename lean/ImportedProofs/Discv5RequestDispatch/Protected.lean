import ImportedProofs.Discv5RequestDispatch.Core

namespace Discv5.RequestDispatch
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Region Address)
open PacketEncode (SameBytes Bytes)
open Layout (atOffset)
open NodesPack (after SlotValue)

set_option maxRecDepth 24000
set_option maxHeartbeats 2600000

def requestTable (l : Layout) := atOffset l.stateArea 233136 4864
def requestCounter (l : Layout) := atOffset l.stateArea 176 8
def sequence (l : Layout) := atOffset l.stateArea 104 8

/-- Stores to request records and the allocation counter preserve the
    generator, local identity, local sequence, session table and queue. -/
structure Protected (l : Layout) (m n : Memory) : Prop where
  work : SameBytes m n (workPrefix l)
  queue : SameBytes m n l.actions
  other : ∀ q, l.stateArea.Contains q → ¬(requestTable l).Contains q →
    ¬(requestCounter l).Contains q → n.read8 q = m.read8 q

variable {l : Layout} {i : Input} {m n t : Memory} {j : Fin 32}

theorem record_inside (v : l.Valid i) {k : Nat} (bound : k < 32) :
    Within (record l k) l.stateArea :=
  offset_within v.state.1 (by change 233136 + 152*k + 152 ≤ 245392; omega) (by decide)

theorem record_disjoint (v : l.Valid i) {a b : Nat} (ha : a < 32) (hb : b < 32) (lt : a < b) :
    (record l a).Disjoint (record l b) := by
  have len : l.stateArea.bytes = 245392 := rfl
  exact offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)

theorem Protected.field (h : Protected l m n) (v : l.Valid i) {off count : Nat}
    (left : off+count ≤ 176) (nonzero : 0 < count) :
    SameBytes m n (atOffset l.stateArea off count) := by
  have len : l.stateArea.bytes = 245392 := rfl
  have sub := offset_within (off := off) (n := count) v.state.1 (by omega) nonzero
  have gap : (atOffset l.stateArea off count).Disjoint (requestTable l) :=
    offsets_apart v.state.1 (by omega) (by omega) nonzero (by decide)
  have sep : (atOffset l.stateArea off count).Disjoint (requestCounter l) :=
    offsets_apart v.state.1 left (by omega) nonzero (by decide)
  exact ⟨sub.1,fun q hz => h.other q (sub.2 q hz) (fun e => gap q ⟨hz,e⟩) (fun e => sep q ⟨hz,e⟩)⟩

theorem Protected.slots (h : Protected l m n) (v : l.Valid i) {k : Nat} (hk : k < 256) :
    SameBytes m n (l.slot k) := by
  have len : l.stateArea.bytes = 245392 := rfl
  have sub := (Layout.slot_inside v hk).trans (Layout.session_inside v)
  have gap : (l.slot k).Disjoint (requestTable l) :=
    offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
  have sep : (requestCounter l).Disjoint (l.slot k) :=
    offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
  exact ⟨sub.1,fun q hz => h.other q (sub.2 q hz) (fun e => gap q ⟨hz,e⟩) (fun e => sep q ⟨e,hz⟩)⟩

theorem Protected.core (h : Protected l m n) (v : l.Valid i) (d : Core m l i) : Core n l i := by
  have src : SameBytes m n l.sourceId := h.field v (by decide) (by decide)
  have key : SameBytes m n l.seed := h.field v (by decide) (by decide)
  have ctr : SameBytes m n l.cursor := h.field v (by decide) (by decide)
  have enough : 24 ≤ l.actions.bytes := by rw [v.queue]; have := v.capacity; omega
  have word (k : Nat) (fit : k+8 ≤ 208) :
      n.read64 (l.scratch.base+BitVec.ofNat 64 k) = m.read64 (l.scratch.base+BitVec.ofNat 64 k) :=
    (work_field h.work fit).first (Nat.le_refl 8)
  have size := word 0 (by decide)
  simp only [BitVec.add_zero] at size
  refine ⟨d.udp,(word 16 (by decide)).trans d.ptr,(h.queue.first (by omega)).trans d.capacity,
    (h.queue.word 16 enough).trans d.used,(word 8 (by decide)).trans d.state,
    (word 24 (by decide)).trans d.now,src.initial_bytes (by change i.localId.toList.length ≤ 32; simp) d.source,
    ⟨fun k => (key.octet k.val k.isLt).trans (d.random.seed k),(ctr.first (Nat.le_refl 8)).trans d.random.cursor⟩,
    ?_,size.trans d.size,(h.queue.word 8 (by omega)).trans d.offset⟩
  intro k hk
  have stable := h.slots v hk
  obtain ⟨sl,count,secret⟩ := d.slots k hk
  exact ⟨slot_kept stable sl,(stable.word 104 (Nat.le_refl 112)).trans count,
    (stable.inside (d := l.writeKey k) (Layout.slot_fields v hk).2.1).initial_bytes
      (by change (i.sessions k).writeKey.toList.length ≤ 16; simp) secret⟩

end Discv5.RequestDispatch
