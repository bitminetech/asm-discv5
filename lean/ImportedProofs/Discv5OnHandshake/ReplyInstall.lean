import ImportedProofs.Discv5OnHandshake.ReplyData

namespace Discv5.OnHandshake
open Arm64 (Memory)
open SendMessage (Layout Within offset_within offsets_apart tableSlot SameSlot workPrefix work_field)
open SendMessage.Layout (atOffset slot_inside session_inside slot_fields)
open PacketEncode (SameBytes Bytes)
open OnMessagePacket (sessions_apart ScanFrame Intact incoming_transfer)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

variable {l : Layout} {d : SendMessage.Input} {i : Input} {m n t : Memory}
  {k : SessionKeys} {j : Nat}

theorem Installed.sessions (h : Installed l i k m n) (v : l.Valid d) (before : Reply.Before m l d) :
    SessionData l (updated d i k) n := by
  have each (b : Nat) (hb : b < 256) :
      SameSlot (tableSlot n (l.slot b).base) ((updated d i k).sessions b).slot ∧
      n.read64 ((l.slot b).base+104) = ((updated d i k).sessions b).counter ∧
      Bytes n (l.writeKey b).base ((updated d i k).sessions b).writeKey.toList := by
    by_cases eq : b = selected i
    · subst b
      simp only [updated,if_true]
      exact ⟨h.slot,h.counter,h.key⟩
    · simp only [updated,if_neg eq]
      have slot := (slot_inside v hb).trans (session_inside v)
      have apart := sessions_apart v (selected_bound i) hb eq
      exact session_kept ⟨slot.1,fun a hit => h.unchanged a (.inr (.inr (slot.2 a hit)))
        (fun x => apart a ⟨hit,x⟩)⟩ v hb before
  exact ⟨fun b hb => (each b hb).1,fun b hb => (each b hb).2.1,fun b hb => (each b hb).2.2⟩

theorem Installed.workspace (h : Installed l i k m n) (v : l.Valid d) : SameBytes m n l.scratch :=
  ⟨v.scratch.1,fun a hit => h.unchanged a (.inl hit)
    (fun x => v.stateScratch a ⟨(chosen_inside v i).2 a x,hit⟩)⟩

theorem Installed.replyData (h : Installed l i k m n) (v : l.Valid d) : ReplyData l m n := by
  have room := v.room
  have diff : (localData l).Disjoint l.sessionArea :=
    offsets_apart v.state.1 (by decide) (by change 200112+112*256 ≤ 245392; decide)
      (by decide) (by decide)
  exact ⟨⟨(local_inside v).1,fun a hit => h.unchanged a (.inr (.inr ((local_inside v).2 a hit)))
    (fun x => diff a ⟨hit,(slot_inside v (selected_bound i)).2 a x⟩)⟩,
    (h.workspace v).slice (off := 0) (len := 208) (by omega),
    ⟨v.actions.1,fun a hit => h.unchanged a (.inr (.inl hit))
      (fun x => v.stateActions a ⟨(chosen_inside v i).2 a x,hit⟩)⟩⟩

theorem Installed.ready (h : Installed l i k m n) (v : l.Valid d)
    (reply : l.origin = .reply) (before : Reply.Before m l d) :
    Reply.Before n l (updated d i k) :=
  (h.replyData v).rebuild v reply before (updated d i k).sessions (h.sessions v before)

structure ReplyKeep (l : Layout) (m n : Memory) : Prop extends ReplyData l m n where
  sessions : SameBytes m n l.sessionArea

theorem ReplyKeep.before (h : ReplyKeep l m n) (v : l.Valid d)
    (reply : l.origin = .reply) (before : Reply.Before m l d) : Reply.Before n l d :=
  h.toReplyData.rebuild v reply before d.sessions (sessions_kept v h.sessions before)

theorem ReplyKeep.scan (v : l.Valid d) (step : ScanFrame l m n) : ReplyKeep l m n := by
  have room := v.room
  have prefixBytes := tables_unchanged v step
  exact ⟨⟨prefixBytes.slice (off := 0) (len := 152) (by change 0+152 ≤ 228784; decide),
    (step.scratch v).slice (off := 0) (len := 208) (by omega),step.actions v⟩,
    prefixBytes.slice (off := 200112) (len := 112*256) (by change 200112+112*256 ≤ 228784; decide)⟩

theorem ReplyKeep.add (v : l.Valid d) (step : AddFrame l m n) : ReplyKeep l m n := by
  have room := v.room
  have total : l.stateArea.bytes = 245392 := rfl
  have first : (localData l).Disjoint (nodeTable l) :=
    offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide)
  have second : (localData l).Disjoint (refresh l) :=
    offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide)
  have third : (nodeTable l).Disjoint l.sessionArea :=
    offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide)
  have fourth : (refresh l).Disjoint l.sessionArea :=
    offsets_apart v.state.1 (by decide) (by omega) (by decide) (by decide)
  exact ⟨⟨⟨(local_inside v).1,fun a h => step a (.inl (.inr (.inr ((local_inside v).2 a h))))
    (fun x => first a ⟨h,x⟩) (fun x => second a ⟨h,x⟩)⟩,
    (step.workspace v).slice (off := 0) (len := 208) (by omega),step.queue v⟩,
    ⟨(session_inside v).1,fun a h => step a (.inl (.inr (.inr ((session_inside v).2 a h))))
      (fun x => third a ⟨x,h⟩) (fun x => fourth a ⟨x,h⟩)⟩⟩

end Discv5.OnHandshake
