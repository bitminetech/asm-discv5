import ImportedProofs.Discv5LookupAdvance.Record

namespace Discv5.LookupAdvance
open CandidateInsert (Candidate)
open RequestDispatch
open SendMessage (Layout)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 2200000

open Crypto.Baseline (Address Region)
open PacketEncode (SameBytes)
open SendMessage (Within offset_within offsets_apart)
open SendMessage.Layout (atOffset)

variable {l : Layout} {i : Input} {peers : Peers} {pos : Nat} {m n : Memory}
  {j : Fin 16} {k : Fin 4} {c : Candidate} {d : SendMessage.Input} {code : Word → Prop}

theorem Remaining.skip (h : Remaining l i peers pos m) :
    Remaining l i peers (pos+1) m :=
  ⟨h.header,h.peer,fun r c lt => h.flags r c (by omega)⟩

theorem Remaining.keep (h : Remaining l i peers pos m)
    (same : SameBytes m n (lookupArea l i.lookup)) :
    Remaining l i peers pos n := by
  have valid := same.valid
  refine ⟨h.header.keep (same.inside (head_in _ _ valid)),?_,?_⟩
  · intro r c atIndex
    exact (h.peer r c atIndex).keep (same.inside (node_in r valid))
  · intro r c later atIndex
    have kept := (same.inside (flag_in r valid)).first (Nat.le_refl 8)
    rw [flag_base] at kept
    exact kept.trans (h.flags r c later atIndex)

def Marked (l : Layout) (code : Word → Prop) (k : Fin 4) (j : Fin 16) (m n : Memory) :=
  Store l code m n ((candidateArea l k j).base+104) 8 1

theorem Marked.change (h : Marked l code k j m n) (g : Space l d code) :
    Edit l code (flagArea l k j) m n := by
  rw [Marked,← flag_base] at h
  exact Store.edit h (flag_in j (lookup_inside g.valid k).1).1

theorem Marked.lookup (h : Marked l code k j m n) (g : Space l d code) :
    LookupEdit l code k m n :=
  ⟨(h.change g).enlarge (flag_in j (lookup_inside g.valid k).1)⟩

theorem Marked.pending (h : Marked l code k j m n) :
    n.read64 ((candidateArea l k j).base+104) = 1 := Store.word h

theorem Marked.next (h : Marked l code i.lookup j m n) (g : Space l d code)
    (before : Remaining l i peers j.val m) : Remaining l i peers (j.val+1) n := by
  have sub := lookup_inside g.valid i.lookup
  have len : (lookupArea l i.lookup).bytes = 1848 := rfl
  have edit := h.change g
  refine ⟨before.header.keep ?_,?_,?_⟩
  · apply edit.field g ((head_in _ _ sub.1).trans sub)
    exact offsets_apart sub.1 (by omega) (by omega) (by decide) (by decide)
  · intro r c atIndex
    apply (before.peer r c atIndex).keep
    apply edit.field g ((node_in r sub.1).trans sub)
    by_cases earlier : r.val ≤ j.val
    · exact offsets_apart sub.1 (by omega) (by omega) (by decide) (by decide)
    · exact SendMessage.disjoint_flip
        (offsets_apart sub.1 (by omega) (by omega) (by decide) (by decide))
  · intro r c later atIndex
    have separate : (flagArea l i.lookup j).Disjoint (flagArea l i.lookup r) :=
      offsets_apart sub.1 (by omega) (by omega) (by decide) (by decide)
    have stable := edit.field g ((flag_in r sub.1).trans sub) (SendMessage.disjoint_flip separate)
    have word := stable.first (Nat.le_refl 8)
    rw [flag_base] at word
    exact word.trans (before.flags r c (by omega) atIndex)

end Discv5.LookupAdvance
