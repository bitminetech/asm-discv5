import ImportedProofs.Discv5SendMessage.Commit

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)
open Layout (slot_fields slot_inside cursor_inside session_inside cursor_sessions field_state)

variable {l : Layout} {i : Input} {m n t : Memory} {j : Nat} {code : Address → Prop}

theorem writes_state (l : Layout) (code : Address → Prop) (q : Address)
    (h : l.stateArea.Contains q) : (scope l code).protected q := .inr (.inr (.inl h))

theorem now_after (v : l.Valid i) (bound : j < 256) (now : m.read64 (l.scratch.base+24) = i.now)
    (count : WordEffect (scope l code).protected m n
      ((l.slot j).base+104) ((i.sessions j).counter+1)) :
    n.read64 (l.scratch.base+24) = i.now := by
  have word := count.footprint (r := l.sequenceField j)
    (fun k hk => Crypto.ARM64.Imported.caller_region_contains_offset _
      (field_state v bound).2.2.1 k hk)
  have stable := word.agree v.scratch.1 (fun _ h => .inr (.inr (.inr (.inl h))))
    (fun q h write => v.stateScratch q ⟨(field_state v bound).2.2.2 q write,h⟩)
  have room := v.room
  exact (stable.word 24 (by omega)).trans now

structure Stamped (l : Layout) (i : Input) (j : Nat) (code : Address → Prop) (m t : Memory) : Prop where
  session : SessionChange l m t i j
  key : SameBytes m t (l.writeKey j)
  scratch : SameBytes m t l.scratch
  queue : SameBytes m t l.actions
  frame : Changes (scope l code).protected m t (edits l j)

theorem after_stamp (v : l.Valid i) (bound : j < 256)
    (count : WordEffect (scope l code).protected m n ((l.slot j).base+104) ((i.sessions j).counter+1))
    (time : WordEffect (scope l code).protected n t ((l.slot j).base+64) (i.now+1)) :
    Stamped l i j code m t := by
  have changed := single_word v bound (writes_state l code) count time
  have first := count.footprint (r := l.sequenceField j)
    (fun k hk => Crypto.ARM64.Imported.caller_region_contains_offset _
      (field_state v bound).2.2.1 k hk)
  have second := time.footprint (r := l.stampField j)
    (fun k hk => Crypto.ARM64.Imported.caller_region_contains_offset _
      (field_state v bound).1.1 k hk)
  have frame : Changes (scope l code).protected m t (edits l j) :=
    (first.widen (two := edits l j) (fun _ h => .inr h)).trans (second.widen (fun _ h => .inl h))
  have inState (q) (h : edits l j q) := (session_inside v).2 q (edit_inside v bound h)
  exact ⟨changed,changed.key v bound,frame.agree v.scratch.1
    (fun _ h => .inr (.inr (.inr (.inl h)))) (fun q h a => v.stateScratch q ⟨inState q a,h⟩),
    frame.agree v.actions.1 (fun _ h => .inr (.inr (.inr (.inr h))))
      (fun q h a => v.stateActions q ⟨inState q a,h⟩),frame⟩

end Discv5.SendMessage
