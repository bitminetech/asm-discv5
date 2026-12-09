import Proofs.Discv5CandidateInsertRISCV64PublicTrace

namespace Discv5.CandidateInsert.RISCV64

open Discv5.Baseline
open Discv5.Bucket.RISCV64 (view)

theorem verified_public_trace : requirements.publicTrace := by
  intro p q s t base u v a b first second same left right
  by_cases self : identifier (view p s) (localId p s) = identifier (view p s) (node s)
  · exact completed_public_trace_local first second same self left right
  by_cases known : alreadyKnown (readNode (view p s) (node s)) (active p s s) = true
  · exact completed_public_trace_duplicate first second same self known left right
  have fresh : alreadyKnown (readNode (view p s) (node s)) (active p s s) = false := by
    cases h : alreadyKnown (readNode (view p s) (node s)) (active p s s) <;> simp_all
  by_cases allowed : remainingPosition p s 0 (count p s s) < capacity
  · exact completed_public_trace_success first second same self fresh allowed left right
  · exact completed_public_trace_full first second same self fresh (Nat.le_of_not_gt allowed) left right

theorem equal : Equal requirements := baseline_of_public_trace verified_public_trace

end Discv5.CandidateInsert.RISCV64

theorem RISCV64.discv5_candidate_insert.equal :
    Discv5.Baseline.Equal Discv5.CandidateInsert.RISCV64.requirements :=
  Discv5.CandidateInsert.RISCV64.equal
