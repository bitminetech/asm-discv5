import ImportedProofs.Discv5LookupAdvance.Result

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open PacketEncode (SameBytes)
open Crypto.Baseline (Region)
open SendMessage (Within)

variable {l : Layout} {d : SendMessage.Input} {code : Word → Prop}
  {m n t : Memory} {r : Region}

abbrev KeepQueue (l : Layout) (m n : Memory) := SameBytes m n l.actions

theorem Unchanged.queue (h : Unchanged l m n) (v : l.Valid d) : KeepQueue l m n :=
  ⟨v.actions.1,fun q hit => h q (.inr (.inr hit))⟩

theorem equal_queue (v : l.Valid d) (same : n = m) : KeepQueue l m n :=
  ⟨v.actions.1,fun q _ => by rw [same]⟩

theorem index_queue (g : Space l d (loan l code)) (a : SaveFrame l code m n)
    (b : SaveFrame l code m t) : KeepQueue l n t :=
  ⟨g.valid.actions.1,fun q hit =>
    ((b.same g).queue g.valid).2 q hit |>.trans (((a.same g).queue g.valid).2 q hit).symm⟩

theorem edit_queue (g : Space l d (loan l code)) (h : Edit l (loan l code) r m n)
    (sub : Within r l.stateArea) : KeepQueue l m n := by
  refine ⟨g.valid.actions.1,?_⟩
  intro q hit
  have area := g.data (q := q) (.inr (.inr hit))
  exact h q area.1 area.2.2 (fun member => g.valid.stateActions q ⟨sub.2 q member,hit⟩)

end Discv5.LookupAdvance
