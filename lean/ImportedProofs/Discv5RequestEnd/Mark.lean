import ImportedProofs.Discv5RequestEnd.Route
import ImportedProofs.Discv5LookupAdvance.Remaining
import ImportedProofs.Discv5LookupAdvance.Space

namespace Discv5.RequestEnd
open RequestDispatch
open SendMessage (Layout Within offset_within offsets_apart)
open Crypto.Baseline (Address Region)
open LookupAdvance (StateAt Identified Peers LookupEdit lookupArea candidateArea lookup_inside
  Header Remaining flagArea nodeArea headArea flag_in node_in head_in flag_base Unchanged)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Peers} {d : SendMessage.Input}
  {m n t : Memory} {code : Address → Prop} {j : Fin 16} {k : Fin 4}

theorem mark_at (w : Address) (a b : Nat) (cs : List Candidate) :
    (mark w a cs)[b]? = cs[b]?.map (fun c => if b = a then {c with state := w} else c) := by
  induction cs generalizing a b with
  | nil => simp [mark]
  | cons c cs ih =>
    cases a <;> cases b <;> simp [mark,ih]

def Answered (l : Layout) (code : Address → Prop) (i : Input) (j : Fin 16) (m n : Memory) :=
  RequestDispatch.Store l code m n ((candidateArea l i.lookup.lookup j).base+104) 8 (answer i)

theorem Answered.change (h : Answered l code i j m n) (g : Space l d code) :
    Edit l code (flagArea l i.lookup.lookup j) m n := by
  rw [Answered,← flag_base] at h
  exact RequestDispatch.Store.edit h (flag_in j (lookup_inside g.valid i.lookup.lookup).1).1

theorem Answered.state (h : Answered l code i j m n) (s : StateAt l d code i.lookup.free m) :
    StateAt l d code (updated i j.val).free n := by
  have edit : LookupEdit l code i.lookup.lookup m n :=
    ⟨(h.change s.space).enlarge (flag_in j (lookup_inside s.space.valid i.lookup.lookup).1)⟩
  exact edit.preserved s

theorem Answered.next (h : Answered l code i j m n) (g : Space l d code)
    (before : Remaining l i.lookup book 0 m) : Remaining l (updated i j.val) book 0 n := by
  have sub := lookup_inside g.valid i.lookup.lookup
  have len : (lookupArea l i.lookup.lookup).bytes = 1848 := rfl
  have edit := h.change g
  have header : Header l i.lookup n := by
    apply before.header.keep
    apply edit.field g ((head_in _ _ sub.1).trans sub)
    exact offsets_apart sub.1 (by omega) (by omega) (by decide) (by decide)
  have size := congrArg List.length (preserves_candidates (answer i) j.val i.lookup.candidates)
  simp only [List.length_map] at size
  refine ⟨⟨header.target,header.found,?_,header.active⟩,?_,?_⟩
  · simp only [updated,size,header.size]
  · intro r c atIndex
    simp only [updated,mark_at,Option.map_eq_some_iff] at atIndex
    obtain ⟨orig,prev,rfl⟩ := atIndex
    have same : SameBytes m n (nodeArea l i.lookup.lookup r) := by
      apply edit.field g ((node_in r sub.1).trans sub)
      by_cases earlier : r.val ≤ j.val
      · exact offsets_apart sub.1 (by omega) (by omega) (by decide) (by decide)
      · exact SendMessage.disjoint_flip
          (offsets_apart sub.1 (by omega) (by omega) (by decide) (by decide))
    have peer := (before.peer r orig prev).keep same
    split <;> exact ⟨peer.id,peer.width,peer.rest,peer.node,peer.udp⟩
  · intro r c _ atIndex
    simp only [updated,mark_at,Option.map_eq_some_iff] at atIndex
    obtain ⟨orig,prev,rfl⟩ := atIndex
    split
    · rename_i eq
      obtain rfl := Fin.ext eq
      exact RequestDispatch.Store.word h
    · rename_i ne
      have separate : (flagArea l i.lookup.lookup r).Disjoint (flagArea l i.lookup.lookup j) := by
        rcases Nat.lt_or_gt_of_ne ne with less|more
        · exact offsets_apart sub.1 (by omega) (by omega) (by decide) (by decide)
        · exact SendMessage.disjoint_flip
            (offsets_apart sub.1 (by omega) (by omega) (by decide) (by decide))
      have stable := edit.field g ((flag_in r sub.1).trans sub) separate
      have word := stable.first (Nat.le_refl 8)
      rw [flag_base] at word
      exact word.trans (before.flags r orig (Nat.zero_le _) prev)

end Discv5.RequestEnd
