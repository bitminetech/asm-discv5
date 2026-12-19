import ImportedProofs.Discv5OnHandshake.SessionRead

namespace Discv5.OnHandshake
open Arm64 (Memory)
open SendMessage (Layout Within offset_within offsets_apart tableSlot SameSlot workPrefix work_field)
open SendMessage.Layout (atOffset slot_inside session_inside slot_fields)
open PacketEncode (SameBytes Bytes)
open OnMessagePacket (sessions_apart ScanFrame Intact incoming_transfer)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {l : Layout} {d : SendMessage.Input} {i : Input} {m n t : Memory}
  {k : SessionKeys} {j : Nat}

def localData (l : Layout) := atOffset l.stateArea 0 152

structure ReplyData (l : Layout) (m n : Memory) : Prop where
  localState : SameBytes m n (localData l)
  work : SameBytes m n (workPrefix l)
  queue : SameBytes m n l.actions

structure SessionData (l : Layout) (d : SendMessage.Input) (n : Memory) : Prop where
  slot : ∀ j < 256, SameSlot (tableSlot n (l.slot j).base) (d.sessions j).slot
  counter : ∀ j < 256, n.read64 ((l.slot j).base+104) = (d.sessions j).counter
  key : ∀ j < 256, Bytes n (l.writeKey j).base (d.sessions j).writeKey.toList

theorem local_inside (v : l.Valid d) : Within (localData l) l.stateArea :=
  offset_within (off := 0) (n := 152) v.state.1 (by change 0+152 ≤ 245392; decide) (by decide)

theorem ReplyData.trans (a : ReplyData l m n) (b : ReplyData l n t) : ReplyData l m t :=
  ⟨a.localState.trans b.localState,a.work.trans b.work,a.queue.trans b.queue⟩

theorem session_kept (h : SameBytes m n (l.slot j)) (v : l.Valid d)
    (hj : j < 256) (before : Reply.Before m l d) :
    SameSlot (tableSlot n (l.slot j).base) (d.sessions j).slot ∧
    n.read64 ((l.slot j).base+104) = (d.sessions j).counter ∧
    Bytes n (l.writeKey j).base (d.sessions j).writeKey.toList := by
  have old := before.slots j hj
  have size : (l.slot j).bytes = 112 := rfl
  refine ⟨⟨(h.word 64 (by omega)).trans old.marker,?_,?_⟩,
    (h.word 104 (by omega)).trans (before.counter j hj),
    (h.inside (slot_fields v hj).2.1).initial_bytes
      (by change (d.sessions j).writeKey.toList.length ≤ 16; simp) (before.key j hj)⟩
  · exact fun b hb => (h.octet b (by omega)).trans (old.id b hb)
  · intro b hb
    have eq := h.octet (32+b) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc] at eq
    exact eq.trans (old.endpoint b hb)

theorem sessions_kept (v : l.Valid d) (h : SameBytes m n l.sessionArea)
    (before : Reply.Before m l d) : SessionData l d n := by
  have field (j : Nat) (hj : j < 256) := session_kept (h.inside (slot_inside v hj)) v hj before
  exact ⟨fun j hj => (field j hj).1,fun j hj => (field j hj).2.1,fun j hj => (field j hj).2.2⟩

theorem ReplyData.rebuild (v : l.Valid d) (reply : l.origin = .reply)
    (data : ReplyData l m n) (before : Reply.Before m l d)
    (sessions : Nat → SendMessage.Session)
    (slots : SessionData l {d with sessions := sessions} n) :
    Reply.Before n l {d with sessions := sessions} := by
  have fits : 24 ≤ l.actions.bytes := by rw [v.queue]; have := v.capacity; omega
  have target : SameBytes m n l.target := by
    rw [Layout.target,reply]
    exact work_field data.work (k := 176) (len := 32) (by decide)
  have endpoint : SameBytes m n l.endpoint := by
    rw [Layout.endpoint,reply]
    exact work_field data.work (k := 32) (len := 32) (by decide)
  have state := data.localState
  have seed : SameBytes m n l.seed := by
    have keep := state.slice (off := 112) (len := 32) (by change 112+32 ≤ 152; decide)
    simpa only [localData,Layout.seed,atOffset,BitVec.add_zero] using keep
  have src : SameBytes m n l.sourceId := by
    have keep := state.slice (off := 72) (len := 32) (by change 72+32 ≤ 152; decide)
    simpa only [localData,Layout.sourceId,atOffset,BitVec.add_zero] using keep
  have cursor : SameBytes m n l.cursor := by
    have keep := state.slice (off := 144) (len := 8) (by change 144+8 ≤ 152; decide)
    simpa only [localData,Layout.cursor,atOffset,BitVec.add_zero] using keep
  have word (b : Nat) (hb : b + 8 ≤ 208) := (work_field data.work (k := b) (len := 8) hb).first (Nat.le_refl 8)
  refine ⟨before.udp,⟨(word 16 (by decide)).trans before.queue.ptr,
    (data.queue.first (by omega)).trans before.queue.capacity,
    (data.queue.word 16 fits).trans before.queue.used,
    fun a => (endpoint.octet a.val (by rw [Layout.endpoint,reply]; exact a.isLt)).trans
      (before.queue.endpoint a)⟩,
    (word 8 (by decide)).trans before.state,(word 24 (by decide)).trans before.now,
    target.initial_bytes ?_ before.peer,
    src.initial_bytes (by change d.localId.toList.length ≤ 32; simp) before.source,
    ⟨fun a => (seed.octet _ a.isLt).trans (before.random.seed a),
      (cursor.first (Nat.le_refl 8)).trans before.random.cursor⟩,
    slots.slot,slots.counter,slots.key,?_,(data.queue.word 8 (by omega)).trans before.offset⟩
  · rw [Layout.target,reply]
    change d.peer.toList.length ≤ 32
    simp
  · have cap := word 0 (by decide)
    simp only [atOffset,BitVec.add_zero] at cap
    exact cap.trans before.size

end Discv5.OnHandshake
