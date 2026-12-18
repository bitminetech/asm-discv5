import ImportedProofs.Discv5OnMessagePacket.Stamp

namespace Discv5.OnMessagePacket
open SendMessage (Layout Within offsets_apart offset_within disjoint_flip SameSlot tableSlot)
open SendMessage.Layout (atOffset slot_inside slot_fields field_state session_inside)
open PacketEncode (SameBytes)
open Arm64 (Memory)

variable {l : Layout} {j k : Nat} {d : SendMessage.Input} {m n : Memory}

theorem Stamped.record (v : l.Valid d) (hj : j < 256) (change : Stamped l d j m n)
    (source : Reply.Before m l d) (hk : k < 256) :
    SameSlot (tableSlot n (l.slot k).base) ((refreshed d j).sessions k).slot := by
  obtain ⟨peer,_,_,other⟩ := change.fields v hj hk
  have old := source.slots k hk
  have len : (atOffset (l.slot k) 0 64).bytes = 64 := rfl
  refine ⟨?_,?_,?_⟩
  · change n.read64 ((l.slot k).base+64) = if k = j then d.now+1 else (d.sessions k).slot.marker
    split
    · subst k; exact change.stamp
    · exact ((other (by assumption)).first (Nat.le_refl 8)).trans old.marker
  · intro a ha
    have eq := peer.octet a (by omega)
    simp only [atOffset,BitVec.add_zero] at eq
    exact eq.trans (old.id a ha)
  · intro a ha
    have eq := peer.octet (32+a) (by omega)
    simp only [atOffset,BitVec.add_zero,BitVec.ofNat_add,← BitVec.add_assoc] at eq
    exact eq.trans (old.endpoint a ha)

theorem Stamped.ready (v : l.Valid d) (hj : j < 256) (reply : l.origin = .reply)
    (change : Stamped l d j m n) (source : Reply.Before m l d) :
    Reply.Before n l (refreshed d j) := by
  have room := v.room
  have fits : 24 ≤ l.actions.bytes := by rw [v.queue]; have := v.capacity; omega
  have stamp := (slot_fields v hj).1.trans (slot_inside v hj)
  have seed := change.agree (Layout.seed_regions v).1
    (stamp.left (disjoint_flip (Layout.seed_regions v).2.2))
  have counter := change.agree (Layout.cursor_inside v)
    (stamp.left (disjoint_flip (Layout.cursor_sessions v)))
  have src : Within l.sourceId l.stateArea :=
    offset_within v.state.1 (by change 72+32 ≤ 245392; decide) (by decide)
  have diff : l.sourceId.Disjoint l.sessionArea :=
    offsets_apart v.state.1 (by decide) (by change 200112+112*256 ≤ 245392; decide)
      (by decide) (by decide)
  have target : SameBytes m n l.target := by
    rw [Layout.target,reply]
    exact change.work.slice (off := 176) (len := 32) (by omega)
  have endpoint : SameBytes m n l.endpoint := by
    rw [Layout.endpoint,reply]
    exact change.work.slice (off := 32) (len := 32) (by omega)
  refine ⟨source.udp,⟨(change.work.word 16 (by omega)).trans source.queue.ptr,
    (change.queue.first (by omega)).trans source.queue.capacity,
    (change.queue.word 16 fits).trans source.queue.used,
    fun a => (endpoint.octet a.val (by rw [Layout.endpoint,reply]; exact a.isLt)).trans
      (source.queue.endpoint a)⟩,
    (change.work.word 8 (by omega)).trans source.state,
    (change.work.word 24 (by omega)).trans source.now,
    target.initial_bytes ?_ source.peer,
    (change.agree src (stamp.left (disjoint_flip diff))).initial_bytes
      (by change d.localId.toList.length ≤ 32; simp) source.source,
    ⟨fun a => (seed.octet _ a.isLt).trans (source.random.seed a),
      (counter.first (Nat.le_refl 8)).trans source.random.cursor⟩,
    fun _ hk => change.record v hj source hk,
    fun k hk => ((change.fields v hj hk).2.2.1.first (Nat.le_refl 8)).trans (source.counter k hk),
    fun k hk => (change.fields v hj hk).2.1.initial_bytes
      (by change (d.sessions k).writeKey.toList.length ≤ 16; simp) (source.key k hk),
    (change.work.first (by omega)).trans source.size,
    (change.queue.word 8 (by omega)).trans source.offset⟩
  rw [Layout.target,reply]
  change d.peer.toList.length ≤ 32
  simp

end Discv5.OnMessagePacket
