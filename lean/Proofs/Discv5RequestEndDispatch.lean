import Reference.Discv5RequestEnd

namespace Discv5.RequestEnd

theorem free_first (i : Input) :
    (reference i).writes = .byte (i.request+124) 0 :: (follow i).writes := rfl

theorem preserves_candidates (w : BitVec 64) (j : Nat) (cs : List CandidateInsert.Candidate) :
    (mark w j cs).map CandidateInsert.Candidate.peer = cs.map CandidateInsert.Candidate.peer := by
  induction cs generalizing j with
  | nil => simp [mark]
  | cons c cs ih => cases j <;> simp [mark,ih]

theorem update_valid (i : Input) (j : Nat) (ok : i.lookup.Valid) : (updated i j).Valid := by
  have len := congrArg List.length (preserves_candidates (answer i) j i.lookup.candidates)
  simp only [List.length_map] at len
  exact ⟨Nat.le_trans (Nat.le_of_eq len) ok.1,ok.2⟩

theorem match_bound {i : Input} {j : Nat} (h : candidate i = some j) :
    j < i.lookup.candidates.length :=
  List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem advances (i : Input) :
    (reference i).advance.isSome = true ↔ i.purpose = 1 ∧ i.lookup.active ≠ 0 := by
  by_cases check : i.purpose = 2
  · simp [reference,follow,check]
  · by_cases h : i.purpose = 1 ∧ i.lookup.active ≠ 0
    · simp only [reference,follow,if_neg check,if_pos h]
      cases candidate i <;> exact iff_of_true rfl h
    · simp only [reference,follow,if_neg check,if_neg h]
      exact iff_of_false (by decide) h

/-- The removal decision uses the incremented register. Only the stored
    count is truncated to a byte, even when the old count is 255. -/
theorem removal_count (x : Byte) :
    (x.setWidth 32 + 1).toNat = x.toNat + 1 ∧
    (x.setWidth 64 + 1).toNat = x.toNat + 1 ∧
    (BitVec.ofNat 8 (x.toNat + 1)) = x + 1 := by
  have bound := x.isLt
  refine ⟨?_,?_,?_⟩
  · rw [BitVec.toNat_add,BitVec.toNat_setWidth,show (1 : BitVec 32).toNat = 1 by decide]
    omega
  · rw [BitVec.toNat_add,BitVec.toNat_setWidth,show (1 : BitVec 64).toNat = 1 by decide]
    omega
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_add]

end Discv5.RequestEnd
