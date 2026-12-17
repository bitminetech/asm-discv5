import ImportedProofs.Discv5RequestStart.Result
import Proofs.Discv5LookupAdvanceSchedule

namespace Discv5.LookupAdvance
open RequestDispatch
open RequestStart (Allocated vacant)
open SendMessage (Layout Within offsets_apart offset_within)
open Crypto.Baseline (Region Address)
open Arm64 (Memory)
open SendMessage.Layout (atOffset)

variable {l : Layout} {i : SendMessage.Input} {m n : Memory} {code : Address → Prop}
  {a : RequestStart.Args} {j : Fin 32}

def lookupArea (l : Layout) (k : Fin 4) := atOffset l.stateArea (238000 + 1848*k.val) 1848

def candidateArea (l : Layout) (k : Fin 4) (r : Fin 16) :=
  atOffset l.stateArea (238000 + 1848*k.val + 56 + 112*r.val) 104

theorem lookup_inside (v : l.Valid i) (k : Fin 4) : Within (lookupArea l k) l.stateArea :=
  offset_within v.state.1 (by change 238000 + 1848*k.val + 1848 ≤ 245392; omega) (by decide)

theorem candidate_address (l : Layout) (k : Fin 4) (r : Fin 16) :
    (candidateArea l k r).base =
      Reference.CandidateFind.slotAddress (lookupArea l k).base r.val := by
  simp only [candidateArea,lookupArea,atOffset,Reference.CandidateFind.slotAddress,
    Reference.CandidateFind.arrayOffset,Reference.CandidateFind.slotSize,
    Nat.mul_comm r.val 112,Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc]

theorem lookup_index (l : Layout) (k : Fin 4) :
    ((lookupArea l k).base - (l.state + 238000)) / 1848 = BitVec.ofNat 64 k.val := by
  change (l.state + BitVec.ofNat 64 (238000 + 1848*k.val) - (l.state + 238000)) / 1848 = _
  rw [BitVec.ofNat_add,← BitVec.add_assoc]
  change ((l.state + 238000) + BitVec.ofNat 64 (1848*k.val) - (l.state + 238000)) / 1848 = _
  rw [BitVec.add_comm (l.state + 238000),BitVec.add_sub_cancel]
  exact (show ∀ j : Fin 4, BitVec.ofNat 64 (1848*j.val) / 1848 = BitVec.ofNat 64 j.val
    by decide +kernel) k

theorem candidate_source (v : l.Valid i) (k : Fin 4) (r : Fin 16) :
    RequestStart.Source l code (candidateArea l k r).base := by
  have size : l.stateArea.bytes = 245392 := rfl
  have hit : Within (candidateArea l k r) l.stateArea :=
    offset_within v.state.1 (by omega) (by decide)
  have sep : (requestTable l).Disjoint (candidateArea l k r) :=
    offsets_apart v.state.1 (by omega) (by omega) (by decide) (by decide)
  exact ⟨hit.1,fun x h => .inr (.inr (.inr (.inl (hit.2 x h)))),
    fun x h y => v.stackState x ⟨y,hit.2 x h⟩,SendMessage.disjoint_flip sep⟩

def Free (l : Layout) (m : Memory) (xs : List (Fin 32)) : Prop :=
  xs.Pairwise (fun p q => p.val < q.val) ∧
    ∀ k : Fin 32, k ∈ xs ↔ marker m l k.val = 0

theorem Free.full {xs : List (Fin 32)} (h : Free l m xs) :
    vacant l m = none ↔ xs = [] := by
  constructor
  · intro full
    cases xs with
    | nil => rfl
    | cons k tail =>
      exact (RequestStart.busy full k.val k.isLt ((h.2 k).mp (by simp))).elim
  · intro empty
    cases eq : vacant l m with
    | none => rfl
    | some v =>
      obtain ⟨lt,zero,_⟩ := RequestStart.first_free eq
      have := (h.2 ⟨v,lt⟩).mpr zero
      simp [empty] at this

theorem Free.first {k : Fin 32} {xs : List (Fin 32)} (h : Free l m (k :: xs))
    (found : vacant l m = some j.val) : j = k := by
  obtain ⟨_,zero,minimal⟩ := RequestStart.first_free found
  rcases List.mem_cons.mp ((h.2 j).mpr zero) with rfl | later
  · rfl
  · have earlier := (List.pairwise_cons.mp h.1).1 j later
    exact (minimal _ earlier ((h.2 k).mp (by simp))).elim

theorem Free.consume {k : Fin 32} {xs : List (Fin 32)} (h : Free l m (k :: xs))
    (step : Allocated l a i code j m n) : j = k ∧ Free l n xs := by
  have same := h.first step.selected
  subst j
  obtain ⟨lt,order⟩ := List.pairwise_cons.mp h.1
  refine ⟨rfl,order,?_⟩
  intro q
  by_cases eq : q = k
  · subst q
    have used : marker n l k.val = 1 := step.image.waiting
    have absent : k ∉ xs := fun present => (Nat.lt_irrefl _) (lt k present)
    simp [absent,used]
  · rw [marker_same (step.untouched q eq),← h.2]
    simp [eq]

theorem Free.preserved {xs : List (Fin 32)} (h : Free l m xs) (g : Space l i code)
    (frame : Reply.SaveFrame l code m n) : Free l n xs := by
  refine ⟨h.1,fun k => ?_⟩
  rw [marker_same ((save_stable g frame).state.inside (record_inside g.valid k.isLt))]
  exact h.2 k

end Discv5.LookupAdvance
