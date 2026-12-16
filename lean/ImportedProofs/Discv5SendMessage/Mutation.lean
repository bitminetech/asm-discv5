import ImportedProofs.Discv5SendMessage.StateArea

namespace Discv5.SendMessage
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open PacketEncode (SameBytes Bytes)
open Layout (slot_fields slot_inside cursor_inside session_inside cursor_sessions field_state)

variable {l : Layout} {i : Input} {m n t u : Memory} {j : Nat}
    {held : Address → Prop} {x y : Word}

def edits (l : Layout) (j : Nat) (q : Address) : Prop :=
  (l.stampField j).Contains q ∨ (l.sequenceField j).Contains q

def updatedBytes (l : Layout) (change : Option Update) (q : Address) : Prop :=
  match change with | none => False | some e => edits l e.index q

def recorded (l : Layout) (m : Memory) : Option Update → Prop
  | none => True
  | some e => m.read64 (l.stampField e.index).base = e.used ∧
      m.read64 (l.sequenceField e.index).base = e.counter

structure StateChange (l : Layout) (m n : Memory) (counter : Word) (change : Option Update) : Prop where
  cursor : n.read64 l.cursor.base = counter
  updated : recorded l n change
  other : ∀ q, l.stateArea.Contains q → ¬l.cursor.Contains q → ¬updatedBytes l change q →
    n.read8 q = m.read8 q

structure Generated (l : Layout) (m n : Memory) (counter : Word) : Prop where
  cursor : n.read64 l.cursor.base = counter
  other : ∀ q, l.stateArea.Contains q → ¬l.cursor.Contains q → n.read8 q = m.read8 q

theorem Generated.initial (c : Generated l m n x) : StateChange l m n x none :=
  ⟨c.cursor,trivial,fun q member free _ => c.other q member free⟩

theorem Generated.of_same (stable : SameBytes m n l.stateArea) (data : Generated l n t x) :
    Generated l m t x :=
  ⟨data.cursor,fun q h free => (data.other q h free).trans (stable.byte q h)⟩

theorem Generated.trans (first : Generated l m n x) (second : Generated l n t y) :
    Generated l m t y :=
  ⟨second.cursor,fun q h free => (second.other q h free).trans (first.other q h free)⟩

theorem Generated.unchanged (g : Generated l m n x) {r : Region} (inState : Within r l.stateArea)
    (free : l.cursor.Disjoint r) : SameBytes m n r :=
  ⟨inState.1,fun q h => g.other q (inState.2 q h) (fun hit => free q ⟨hit,h⟩)⟩

theorem Generated.sessions (v : l.Valid i) (g : Generated l m n x) : SameBytes m n l.sessionArea :=
  g.unchanged (session_inside v) (cursor_sessions v)

theorem Generated.next (v : l.Valid i) (g : Generated l m n y) (old : Generator m l i x) :
    Generator n l i y := by
  obtain ⟨area,free,_⟩ := Layout.seed_regions v
  have keep := g.unchanged area (disjoint_flip free)
  exact ⟨fun k => (keep.octet k.val k.isLt).trans (old.seed k),g.cursor⟩

structure SessionChange (l : Layout) (m n : Memory) (i : Input) (j : Nat) : Prop where
  stamp : n.read64 (l.stampField j).base = i.now+1
  sequence : n.read64 (l.sequenceField j).base = (i.sessions j).counter+1
  other : ∀ q, l.stateArea.Contains q → ¬edits l j q → n.read8 q = m.read8 q

theorem single_word (v : l.Valid i) (bound : j < 256)
    (st : ∀ q, l.stateArea.Contains q → held q)
    (count : WordEffect held m n ((l.slot j).base+104) ((i.sessions j).counter+1))
    (used : WordEffect held n t ((l.slot j).base+64) (i.now+1)) :
    SessionChange l m t i j := by
  obtain ⟨_,_,_,_,_,away⟩ := slot_fields v bound
  have first := count.footprint (r := l.sequenceField j)
    (fun k hk => Crypto.ARM64.Imported.caller_region_contains_offset _
      (field_state v bound).2.2.1 k hk)
  have second := used.footprint (r := l.stampField j)
    (fun k hk => Crypto.ARM64.Imported.caller_region_contains_offset _
      (field_state v bound).1.1 k hk)
  have keep := second.agree (field_state v bound).2.2.1
    (fun q h => st q ((field_state v bound).2.2.2 q h))
    (fun q h hit => away q ⟨hit,h⟩)
  refine ⟨used.valueAt,(keep.first (Nat.le_refl 8)).trans count.valueAt,?_⟩
  intro q h outside
  exact (second q (st q h) (fun hit => outside (.inl hit))).trans
    (first q (st q h) (fun hit => outside (.inr hit)))

end Discv5.SendMessage
