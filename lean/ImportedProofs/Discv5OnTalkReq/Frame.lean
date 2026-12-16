import ImportedProofs.Discv5OnTalkReq.Space

namespace Discv5.OnTalkReq
open SendMessage
open Arm64 (Memory)
open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open Copy.ARM64 (readBytes readBytes_length)
open Reply (read_index)
set_option maxRecDepth 9000

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
    {m n t u v w : Memory} {q : Address}

structure Parsed (m : Memory) (l : Layout) (id : Id) : Prop where
  size : (m.read64 (l.scratch.base+72)).toNat = id.length
  bytes : readBytes m (l.scratch.base+64) id.length = id

def CallFrame (l : Layout) (code : Address → Prop) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ nested l q → n.read8 q = m.read8 q

def PartialFrame (l : Layout) (code : Address → Prop) (id : Id) (m n : Memory) :=
  ∀ q, footprint l code q → ¬ nested l q → ¬ (Reply.fields l (response id)).Contains q →
    n.read8 q = m.read8 q

theorem parsed_kept (g : Space l i id code) (save : SaveFrame l code m n) (call : CallFrame l code n t)
    (h : Parsed m l id) : Parsed t l id := by
  have pre : Within (workPrefix l) l.scratch :=
    offset_within g.inner.valid.scratch.1 (by have := g.inner.valid.room; omega) (by decide)
  have same : SameBytes m t (workPrefix l) := by
    refine ⟨pre.1,?_⟩
    intro q hit
    obtain ⟨a,b,c⟩ := g.data (.inr (.inl (pre.2 q hit)))
    exact (call _ a c).trans (save _ a b)
  constructor
  · have eq := (work_field same (k := 72) (by decide)).first (Nat.le_refl 8)
    exact (congrArg BitVec.toNat eq).trans h.size
  · apply Eq.trans _ h.bytes
    apply List.ext_getElem
    · rw [readBytes_length,readBytes_length]
    intro j hj _
    rw [readBytes_length] at hj
    rw [read_index _ _ _ _ hj,read_index _ _ _ _ hj]
    have hit := work_field same (k := 64) (len := 8) (by decide)
    exact hit.octet j (by have := g.idSize; change j < 8; omega)

open Reply (Before Stable)

theorem before (v : l.Valid i) (source : Before m l i) (frame : Stable l m n)
    : Before n l i := by
  have same : Borrowed l m n :=
    ⟨frame.work,frame.state.inside (request_regions v).1,frame.actions⟩
  have enough : 24 ≤ l.actions.bytes := by rw [v.queue]; have := v.capacity; omega
  have address (k : Nat) (room : k+8 ≤ 208) :
      n.read64 (l.scratch.base+BitVec.ofNat 64 k) = m.read64 (l.scratch.base+BitVec.ofNat 64 k) :=
    (work_field same.prefixBytes room).first (Nat.le_refl 8)
  have size : l.endpoint.bytes = 32 := by unfold Layout.endpoint; cases l.origin <;> rfl
  have slots (k : Nat) (h : k < 256) : SameBytes m n (l.slot k) :=
    frame.state.inside ((Layout.slot_inside v h).trans (Layout.session_inside v))
  have src : Within l.sourceId l.stateArea :=
    offset_within v.state.1 (by change 72+32 ≤ 245392; decide) (by decide)
  refine ⟨source.udp,⟨(address 16 (by decide)).trans source.queue.ptr,
    (same.queue.first (by omega)).trans source.queue.capacity,
    (same.queue.word 16 enough).trans source.queue.used,
    fun k => (same.endpoint.octet k.val (by rw [size]; exact k.isLt)).trans (source.queue.endpoint k)⟩,
    (address 8 (by decide)).trans source.state,(address 24 (by decide)).trans source.now,
    same.target.initial_bytes ?_ source.peer,
    (frame.state.inside (d := l.sourceId) src).initial_bytes (by change i.localId.toList.length ≤ 32; simp) source.source,
    generator_preserved v source.random frame.state,
    fun k h => slot_kept (slots k h) (source.slots k h),
    fun k h => ((slots k h).word 104 (Nat.le_refl 112)).trans (source.counter k h),
    fun k h => (frame.state.inside (d := l.writeKey k) (Layout.field_state v h).2.1).initial_bytes
      (by change (i.sessions k).writeKey.toList.length ≤ 16; simp) (source.key k h),
    ?_,(frame.actions.word 8 (by omega)).trans source.offset⟩
  · have target : l.target.bytes = 32 := by unfold Layout.target; cases l.origin <;> rfl
    simp [target]
  · have zero := address 0 (by decide)
    change n.read64 (l.scratch.base+0#64) = m.read64 (l.scratch.base+0#64) at zero
    rw [BitVec.add_zero] at zero
    exact zero.trans source.size


theorem protected_data (g : Space l i id code) (same : ∀ q, Reply.Data l q → footprint l code q → ¬ nested l q →
      ¬ (Reply.fields l (response id)).Contains q → n.read8 q = m.read8 q) :
    Reply.Stable l m n := by
  have v := g.inner.valid
  have pre : Within (workPrefix l) l.scratch :=
    offset_within v.scratch.1 (by have := v.room; omega) (by decide)
  have keep (q) (d : Reply.Data l q) (away : ¬ (Reply.fields l (response id)).Contains q) :
      n.read8 q = m.read8 q :=
    same q d (g.data d).1 (g.data d).2.2 away
  refine ⟨⟨v.state.1,fun q hit => keep _ (.inl hit) (fun h =>
      v.stateScratch q ⟨hit,g.inner.source.2 _ h⟩)⟩,
    ⟨pre.1,fun q hit => keep _ (.inr (.inl (pre.2 _ hit))) ?_⟩,
    ⟨v.actions.1,fun q hit => keep _ (.inr (.inr hit)) (fun h =>
      v.scratchActions q ⟨g.inner.source.2 _ h,hit⟩)⟩⟩
  intro h
  have pos := g.start
  have top := hit.2
  simp only [workPrefix,Layout.atOffset,BitVec.add_zero] at top
  have bound : (Reply.payload l).base.toNat ≤ q.toNat := h.1
  omega

end Discv5.OnTalkReq
