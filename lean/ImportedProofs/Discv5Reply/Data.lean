import ImportedProofs.Discv5Reply.Descriptor
import ImportedProofs.Discv5SendMessage.Release
import ImportedProofs.Discv5SendMessage.Prelude

namespace Discv5.Reply
open SendMessage
open Arm64 (Memory)
open PacketEncode (Bytes SameBytes)
open Crypto.Baseline (Region Address)
open Layout (atOffset)

variable {l : Layout} {i : Input} {m n : Memory} {r : Request}

def payload (l : Layout) := atOffset l.scratch 11016 1280

structure Before (m : Memory) (l : Layout) (i : Input) : Prop where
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
  size : m.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes
  offset : m.read64 (l.actions.base+8) = 24

structure Stable (l : Layout) (m n : Memory) : Prop where
  state : SameBytes m n l.stateArea
  work : SameBytes m n (workPrefix l)
  actions : SameBytes m n l.actions

theorem stable (v : l.Valid i)
    (same : ∀ q, (l.stateArea.Contains q ∨ l.scratch.Contains q ∨ l.actions.Contains q) →
      ¬ l.plaintext.Contains q → n.read8 q = m.read8 q) : Stable l m n := by
  have room := v.room
  have msg : Within l.plaintext l.scratch := offset_within v.scratch.1 (by omega) (by decide)
  have pre : Within (workPrefix l) l.scratch := offset_within v.scratch.1 (by omega) (by decide)
  have sep : (workPrefix l).Disjoint l.plaintext :=
    offsets_apart v.scratch.1 (by decide) (by omega) (by decide) (by decide)
  exact ⟨⟨v.state.1,fun q h => same q (.inl h) fun p => v.stateScratch q ⟨h,msg.2 q p⟩⟩,
    ⟨pre.1,fun q h => same q (.inr (.inl (pre.2 q h))) fun p => sep q ⟨h,p⟩⟩,
    ⟨v.actions.1,fun q h => same q (.inr (.inr h)) fun p => v.scratchActions q ⟨msg.2 q p,h⟩⟩⟩

theorem Stable.ready (v : l.Valid i) (source : Before m l i) (frame : Stable l m n)
    (message : Crypto.HMACSHA256.EncodedByteList n l.plaintext.base ⟨1304,l.messageOffset,i.plaintext⟩) :
    Inputs n l i ∧ n.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes ∧
    n.read64 (l.actions.base+8) = 24 := by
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
  refine ⟨⟨source.udp,⟨(address 16 (by decide)).trans source.queue.ptr,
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
    message⟩,?_,(frame.actions.word 8 (by omega)).trans source.offset⟩
  · have target : l.target.bytes = 32 := by unfold Layout.target; cases l.origin <;> rfl
    simp [target]
  · have zero := address 0 (by decide)
    change n.read64 (l.scratch.base+0#64) = m.read64 (l.scratch.base+0#64) at zero
    rw [BitVec.add_zero] at zero
    exact zero.trans source.size

end Discv5.Reply
