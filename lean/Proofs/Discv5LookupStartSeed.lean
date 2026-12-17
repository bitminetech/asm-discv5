import Reference.Discv5LookupStart

namespace Discv5.LookupStart
open CandidateInsert (Candidate)

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

def Seeded (xs : List Candidate) : Prop :=
  xs.length ≤ 16 ∧ ∀ c ∈ xs, c.state = 0

theorem vacant_none (i : Input) :
    vacant i = none ↔ ∀ k, i.active k ≠ 0 := by
  have cover : ∀ k : Fin 4, k ∈ ([0,1,2,3] : List (Fin 4)) := by decide +kernel
  rw [vacant,List.find?_eq_none]
  simp [cover]

theorem seed_preserves (i : Input) (k : Nat) {xs : List Candidate} (h : Seeded xs) :
    Seeded (seed i xs k) := by
  simp only [seed]
  split
  · simp only [CandidateInsert.reference]
    split
    · exact h
    · refine ⟨?_,?_⟩
      · change (List.take 16 _).length ≤ 16
        rw [List.length_take]
        exact Nat.min_le_left _ _
      · intro c hc
        rcases List.mem_append.mp (List.mem_of_mem_take hc) with l | r
        · exact h.2 c (List.mem_of_mem_take l)
        · rcases List.mem_cons.mp r with eq | tail
          · subst c
            rfl
          · exact h.2 c (List.mem_of_mem_drop tail)
  · exact h

theorem seededPrefix_next (i : Input) (n : Nat) :
    seededPrefix i (n+1) = seed i (seededPrefix i n) n := by
  simp [seededPrefix,List.range_succ,List.foldl_append]

theorem seededPrefix_seeded (i : Input) (n : Nat) : Seeded (seededPrefix i n) := by
  induction n with
  | zero => simp [seededPrefix,Seeded]
  | succ n ih =>
    rw [seededPrefix_next]
    exact seed_preserves i n ih

theorem first_pass (i : Input) (slot : Fin 4) :
    (lookup i slot).pending = 0 ∧ (lookup i slot).fresh = seededPrefix i NodeFind.slotCount := by
  have h := (seededPrefix_seeded i NodeFind.slotCount).2
  change ((seededPrefix i NodeFind.slotCount).filter LookupAdvance.asked).length = 0 ∧
    (seededPrefix i NodeFind.slotCount).filter LookupAdvance.eligible = _
  constructor
  · rw [List.length_eq_zero_iff,List.filter_eq_nil_iff]
    intro c mem
    simp [LookupAdvance.asked,h c mem]
  · apply List.filter_eq_self.mpr
    intro c mem
    simp [LookupAdvance.eligible,h c mem]

theorem call_valid (i : Input) (slot : Fin 4)
    (ordered : i.free.Pairwise (fun a b => a.val < b.val)) :
    (lookup i slot).Valid :=
  ⟨(seededPrefix_seeded i NodeFind.slotCount).1,ordered⟩

end Discv5.LookupStart
