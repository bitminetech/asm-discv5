import ImportedProofs.Discv5LookupAdvance.Preserve
import ImportedProofs.Discv5LookupStart.Route

namespace Discv5.LookupStart
open RequestDispatch
open SendMessage (Layout Within offset_within)
open Crypto.Baseline (Address Region)
open LookupAdvance (Identified Peers StateAt LookupEdit lookupArea candidateArea lookup_inside)
open CandidateInsert (Candidate)
open SendMessage.Layout (atOffset)
open PacketEncode (SameBytes)
open Arm64 (Memory)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

abbrev Directory := CandidateInsert.Node → SendMessage.Input

def memberArea (l : Layout) (n : Nat) := atOffset l.stateArea (2096+448*n) 105

def tailBytes (m : Memory) (q : Address) :=
  (List.range 72).map fun r => m.read8 (q+32+BitVec.ofNat 64 r)

structure NodeAt (m : Memory) (q : Address) (a : CandidateInsert.Node) : Prop where
  id : Identified m q a.id
  rest : a.publicKeyAndEndpoint = tailBytes m q

structure Table (l : Layout) (i : Input) (book : Directory) (m : Memory) : Prop where
  localId : Identified m (l.state+72) i.localId
  flags : ∀ n < NodeFind.slotCount, m.read8 ((memberArea l n).base+104) = (i.nodes n).marker
  member : ∀ n < NodeFind.slotCount, (i.nodes n).marker = 1 →
    NodeAt m (memberArea l n).base (i.nodes n).node ∧
    Node m (memberArea l n).base (book (i.nodes n).node) ∧
    (book (i.nodes n).node).destination.wellFormed

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input}
  {m t : Memory} {a : CandidateInsert.Node} {q b : Address} {n : Nat} {k : Fin 4}

theorem member_inside (v : l.Valid d) (bound : n < NodeFind.slotCount) :
    Within (memberArea l n) l.stateArea := by
  apply offset_within v.state.1 _ (by decide)
  change n < 442 at bound
  change 2096+448*n+105 ≤ 245392
  omega

theorem NodeAt.rest_at (h : NodeAt m q a) (r : Nat) (bound : r < 72) :
    a.publicKeyAndEndpoint[r]? = some (m.read8 (q+32+BitVec.ofNat 64 r)) := by
  rw [h.rest,tailBytes,List.getElem?_map,List.getElem?_range]
  simp
  exact bound

theorem NodeAt.same (h : NodeAt m q a) (z : NodeAt t b a) (r : Nat) (bound : r < 104) :
    t.read8 (b+BitVec.ofNat 64 r) = m.read8 (q+BitVec.ofNat 64 r) := by
  by_cases head : r < 32
  · exact (z.id r head).trans (h.id r head).symm
  have fit : r-32 < 72 := by omega
  have eq := Option.some.inj ((z.rest_at _ fit).symm.trans (h.rest_at _ fit))
  rw [show r = 32+(r-32) by omega,BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc]
  exact eq

theorem copy_node (same : ∀ r < 104,
    t.read8 (b+BitVec.ofNat 64 r) = m.read8 (q+BitVec.ofNat 64 r)) (h : Node m q d) :
    Node t b d := by
  constructor
  · intro r hr
    rw [same r (by simp at hr; omega)]
    exact h.peer r hr
  · intro j
    have keep := same (72+j.val) (by omega)
    rw [BitVec.ofNat_add,← BitVec.add_assoc,← BitVec.add_assoc] at keep
    exact keep.trans (h.endpoint j)

theorem seeded_source (i : Input) {c : Candidate} (hit : c ∈ seededPrefix i n) :
    ∃ j < n, (i.nodes j).marker = 1 ∧ (i.nodes j).node = c.peer := by
  induction n with
  | zero => simp [seededPrefix] at hit
  | succ n ih =>
    by_cases prior : c ∈ seededPrefix i n
    · obtain ⟨j,lt,marker,eq⟩ := ih prior
      exact ⟨j,by omega,marker,eq⟩
    rw [seededPrefix_next,seed] at hit
    split at hit
    · rename_i marker
      refine ⟨n,by omega,marker,?_⟩
      simp only [CandidateInsert.reference] at hit
      split at hit
      · exact False.elim (prior hit)
      rcases List.mem_append.mp (List.mem_of_mem_take hit) with left|right
      · exact False.elim (prior (List.mem_of_mem_take left))
      rcases List.mem_cons.mp right with eq|tail
      · rw [eq]
      · exact False.elim (prior (List.mem_of_mem_drop tail))
    · contradiction

def recipients (i : Input) (book : Directory) (fallback : SendMessage.Input) : Peers :=
  fun j => match (seededPrefix i NodeFind.slotCount)[j.val]? with
    | some c => book c.peer
    | none => fallback

theorem Table.addressed (h : Table l i book m) {c : Candidate}
    (hit : c ∈ seededPrefix i NodeFind.slotCount) (atSlot : NodeAt t q c.peer) :
    Node t q (book c.peer) ∧ (book c.peer).destination.wellFormed := by
  obtain ⟨j,lt,marker,eq⟩ := seeded_source i hit
  obtain ⟨source,data,udp⟩ := h.member j lt marker
  rw [eq] at source data udp
  exact ⟨copy_node (source.same atSlot) data,udp⟩

end Discv5.LookupStart
