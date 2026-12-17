import ImportedProofs.Discv5LookupAdvance.Route

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open SendMessage (Within offset_within offsets_apart workPrefix work_field)
open SendMessage.Layout (atOffset)

variable {l : Layout} {i : SendMessage.Input} {code : Address → Prop} {m n : Memory}
  {k : Fin 4} {xs : List (Fin 32)}

structure LookupEdit (l : Layout) (code : Address → Prop) (k : Fin 4) (m n : Memory) : Prop where
  frame : Edit l code (lookupArea l k) m n

theorem LookupEdit.work (h : LookupEdit l code k m n) (g : Space l i code) :
    SameBytes m n (workPrefix l) := by
  have pre : Within (workPrefix l) l.scratch := g.scratch_inside (by decide) (by decide)
  refine ⟨pre.1,?_⟩
  intro q b
  have d := g.data (.inr (.inl (pre.2 q b)))
  exact h.frame q d.1 d.2.2 fun e =>
    g.valid.stateScratch q ⟨(lookup_inside g.valid k).2 q e,pre.2 q b⟩

theorem LookupEdit.queue (h : LookupEdit l code k m n) (g : Space l i code) :
    SameBytes m n l.actions := by
  refine ⟨g.valid.actions.1,?_⟩
  intro q b
  have d := g.data (.inr (.inr b))
  exact h.frame q d.1 d.2.2 fun e =>
    g.valid.stateActions q ⟨(lookup_inside g.valid k).2 q e,b⟩

theorem LookupEdit.field (h : LookupEdit l code k m n) (g : Space l i code) {off count : Nat}
    (left : off+count ≤ 238000) (nonzero : 0 < count) :
    SameBytes m n (atOffset l.stateArea off count) := by
  have len : l.stateArea.bytes = 245392 := rfl
  have sub := offset_within (off := off) (n := count) g.valid.state.1 (by omega) nonzero
  have gap : (atOffset l.stateArea off count).Disjoint (lookupArea l k) :=
    offsets_apart g.valid.state.1 (by omega) (by omega) nonzero (by decide)
  exact h.frame.field g sub gap

theorem LookupEdit.core (h : LookupEdit l code k m n) (g : Space l i code) (d : Core m l i) :
    Core n l i := by
  have v := g.valid
  have work := h.work g
  have queue := h.queue g
  have src : SameBytes m n l.sourceId := h.field g (by decide) (by decide)
  have key : SameBytes m n l.seed := h.field g (by decide) (by decide)
  have ctr : SameBytes m n l.cursor := h.field g (by decide) (by decide)
  have enough : 24 ≤ l.actions.bytes := by rw [v.queue]; have := v.capacity; omega
  have word (k : Nat) (fit : k+8 ≤ 208) :
      n.read64 (l.scratch.base+BitVec.ofNat 64 k) = m.read64 (l.scratch.base+BitVec.ofNat 64 k) :=
    (work_field work fit).first (Nat.le_refl 8)
  have size := word 0 (by decide)
  simp only [BitVec.add_zero] at size
  refine ⟨d.udp,(word 16 (by decide)).trans d.ptr,(queue.first (by omega)).trans d.capacity,
    (queue.word 16 enough).trans d.used,(word 8 (by decide)).trans d.state,
    (word 24 (by decide)).trans d.now,src.initial_bytes (by change i.localId.toList.length ≤ 32; simp) d.source,
    ⟨fun k => (key.octet k.val k.isLt).trans (d.random.seed k),(ctr.first (Nat.le_refl 8)).trans d.random.cursor⟩,
    ?_,size.trans d.size,(queue.word 8 (by omega)).trans d.offset⟩
  intro k hk
  have stable : SameBytes m n (l.slot k) := h.field g (by omega) (by decide)
  obtain ⟨sl,count,secret⟩ := d.slots k hk
  exact ⟨SendMessage.slot_kept stable sl,(stable.word 104 (Nat.le_refl 112)).trans count,
    (stable.inside (d := l.writeKey k) (Layout.slot_fields v hk).2.1).initial_bytes
      (by change (i.sessions k).writeKey.toList.length ≤ 16; simp) secret⟩

theorem LookupEdit.preserved (h : LookupEdit l code k m n) (data : StateAt l i code xs m) :
    StateAt l i code xs n := by
  refine ⟨data.space,h.core data.space data.data,data.room.1,fun j => ?_⟩
  have stable : SameBytes m n (record l j.val) := h.field data.space (by omega) (by decide)
  rw [marker_same stable]
  exact data.room.2 j

end Discv5.LookupAdvance
