import Proofs.Discv5CandidateInsertX86_64Accepted

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline

def duplicate (initial : Cpu) : Bool := alreadyKnown (readNode initial.mem (node initial)) (active initial initial)

theorem match_candidate (initial : Cpu) (i : Nat) :
    Discv5.Reference.CandidateFind.idMatches (candidateQuery initial) (candidateSlot initial) i =
      ((readSlot initial initial i).peer.id == (readNode initial.mem (node initial)).id) := by
  unfold Discv5.Reference.CandidateFind.idMatches candidateQuery candidateSlot
  change (Discv5.Reference.byteEqual
    (fun j => initial.mem.read (slot initial i + BitVec.ofNat 64 j))
    (fun j => initial.mem.read (node initial + BitVec.ofNat 64 j)) 32 == 1#64) = _
  rw [compare_id]
  change ((if identifier initial.mem (slot initial i) = identifier initial.mem (node initial) then 1#64 else 0#64) == 1#64) =
    (identifier initial.mem (slot initial i) == identifier initial.mem (node initial))
  by_cases same : identifier initial.mem (slot initial i) = identifier initial.mem (node initial) <;> simp [same]

theorem duplicate_result {a : Authority} {initial : Cpu} (entry : Entry a initial) :
    candidateResult initial ≠ 0#64 ↔ duplicate initial = true := by
  let first := (List.range (count initial)).find? (Discv5.Reference.CandidateFind.idMatches (candidateQuery initial) (candidateSlot initial))
  have found : candidateResult initial = (first.map (slot initial)).getD 0 := by
    rfl
  have listed : first.isSome = true ↔ duplicate initial = true := by
    unfold first duplicate alreadyKnown active
    rw [List.isSome_find?, List.any_map, List.any_eq_true, List.any_eq_true]
    constructor <;> rintro ⟨i, mem, same⟩
    · exact ⟨i, mem, (match_candidate initial i).symm.trans same⟩
    · exact ⟨i, mem, (match_candidate initial i).trans same⟩
  rw [← listed, found]
  cases result : first with
  | none => simp
  | some index =>
    have inRange : index < count initial := List.mem_range.mp (List.mem_of_find?_eq_some result)
    have positive : slot initial index ≠ 0#64 := by
      intro zero
      have atSlot := slotBaseNat entry (Nat.lt_of_lt_of_le inRange entry.countLimit)
      rw [zero] at atSlot
      change 0 = (lookup initial).toNat + 56 + index * 112 at atSlot
      omega
    simpa using positive

end Discv5.CandidateInsert.X86_64
