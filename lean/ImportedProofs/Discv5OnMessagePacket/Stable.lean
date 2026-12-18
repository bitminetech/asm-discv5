import ImportedProofs.Discv5OnMessagePacket.OpenKeep
import ImportedProofs.Discv5Reply.Data

namespace Discv5.Reply
open SendMessage
open PacketEncode (SameBytes)
open Arm64 (Memory)

variable {l : Layout} {i : Input} {m n : Memory}

theorem Stable.before (v : l.Valid i) (source : Before m l i) (frame : Stable l m n) :
    Before n l i := by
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

end Discv5.Reply

namespace Discv5.OnMessagePacket
open SendMessage (Layout Lookup field_endpoint)
open Arm64 (Memory)

variable {l : Layout} {i : Input} {d : SendMessage.Input} {m n t : Memory}

theorem Intact.stable (v : l.Valid d) (keep : Intact l m n) : Reply.Stable l m n :=
  Reply.stable v (fun q h _ => keep q (by
    rcases h with state|work|queue
    · exact .inr (.inr state)
    · exact .inl work
    · exact .inr (.inl queue)))

theorem OpenKeep.stable (v : l.Valid d) (keep : OpenKeep l m n) : Reply.Stable l m n :=
  Reply.stable v (fun q h => keep q (.inl (by
    rcases h with state|work|queue
    · exact .inr (.inr state)
    · exact .inl work
    · exact .inr (.inl queue))))

theorem session_data (source : Reply.Before m l d) : Lookup m l d :=
  ⟨source.state,source.peer,field_endpoint source.queue,source.slots⟩

theorem Encrypted.advance {off : Nat} (valid : l.Valid d) (decoded : Decoded i)
    (start : Encrypted l i off m) (frame : Intact l m n) : Encrypted l i off n := by
  have work := frame.scratch valid
  have state := frame.state valid
  have room := valid.room
  have len : l.stateArea.bytes = 245392 := rfl
  have aad := (work.slice (off := 136) (len := 1064) (by omega)).slice (off := 528)
    (len := 536) (by change 528 + 536 ≤ 1064; decide)
  refine ⟨start.layout,(work.slice (off := 8080) (len := 1304) (by omega)).list
    start.layout (Nat.le_refl _) start.packet,aad.list decoded.matching.layouts.1
    (Nat.le_refl _) start.aad,?_,?_,
    ((work.slice (off := 5472) (len := 1304) (by omega)).first (by change 8 ≤ 1304; decide)).trans start.capacity⟩
  · intro j
    have nonce := (work.slice (off := 136) (len := 1064) (by omega)).slice
      (off := 16) (len := 12) (by change 16 + 12 ≤ 1064; decide)
    exact (nonce.octet _ j.isLt).trans (start.nonce j)
  · intro k hk j
    exact ((state.slice (off := 200112+112*k+88) (len := 16) (by omega)).octet _ j.isLt).trans
      (start.key k hk j)

end Discv5.OnMessagePacket
