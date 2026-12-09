import Models.Discv5CandidateInsertRISCV64Public
import Proofs.Discv5CandidateInsertRISCV64Native
import Proofs.Discv5CandidateInsertReferencePublic

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Discv5.Baseline
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine link)

theorem candidate_ids_public {p q : Placement} {s t : Machine} (pub : SamePublic p q s t) :
    publicCandidateIds (active p s s) = publicCandidateIds (active q t t) := by
  apply List.ext_getElem
  · simp [publicCandidateIds, active_length, pub.countEq]
  · intro i first second
    simp only [publicCandidateIds, List.getElem_map, active_read]
    apply pub.candidates
    simpa [publicCandidateIds, active_length] using first

theorem result_bit_public {p q : Placement} {s t : Machine} (pub : SamePublic p q s t) :
    (result p s).1 = (result q t).1 := by
  apply reference_accept_public pub.localId pub.targetId pub.incomingId
  exact candidate_ids_public pub

/-- Completed executions with matching public inputs disclose the same return
bit; their protected physical memory remains framed by each call's contract. -/
theorem returned_bit_public {p q : Placement} {s t a b : Machine} {base : Address}
    {left right : List Access} (first : Entry p s base) (second : Entry q t base)
    (checked : Checked) (pub : SamePublic p q s t)
    (runA : Replay base (link s) s left a) (runB : Replay base (link t) t right b)
    (outA : a.regs.get? .PC = some (link s)) (outB : b.regs.get? .PC = some (link t)) :
    a.regs.get? .x10 = b.regs.get? .x10 ∧ Frame p s a ∧ Frame q t b := by
  obtain ⟨frameA, _, _, valueA, _⟩ := native_reference_universal first checked runA outA
  obtain ⟨frameB, _, _, valueB, _⟩ := native_reference_universal second checked runB outB
  refine ⟨?_, frameA, frameB⟩
  rw [valueA, valueB, result_bit_public pub]

end Discv5.CandidateInsert.RISCV64
