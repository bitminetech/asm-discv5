import Requirements.Discv5CandidateInsertRISCV64
import Proofs.Discv5CandidateInsertRISCV64UniversalTrace

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement savedGpr)

theorem verified_reference : requirements.reference := by
  intro p s base t trace entry completed
  obtain ⟨frame, sp, saved, ret, active⟩ := checked_reference_universal entry completed.1 completed.2
  exact ⟨ret, active, checked_zero_preserves_lookup entry completed.1 completed.2⟩

theorem verified_abi : requirements.abi := by
  intro p s base t trace entry completed
  obtain ⟨_, sp, saved, _, _⟩ := checked_reference_universal entry completed.1 completed.2
  exact ⟨completed.2, sp, saved⟩

theorem verified_memory_safety : requirements.memorySafety := by
  intro p s base t trace entry completed
  obtain ⟨_, frame, _, _, _, _, grants⟩ := checked_universal_trace_granted entry completed.1 completed.2
  have ordinary := checked_data_ordinary entry completed.1
  refine ⟨?_, frame.stable.2, frame.outside⟩
  intro event seen
  obtain ⟨data, fetch⟩ := grants event seen
  obtain ⟨readOrdinary, writeOrdinary⟩ := ordinary event seen
  refine ⟨fetch, ?_, ?_⟩
  · intro a n hit i fits
    exact ⟨(data.1 a n hit i fits).1, (data.1 a n hit i fits).2, readOrdinary a n hit i fits⟩
  · intro a n hit i fits
    exact ⟨(data.2 a n hit i fits).1, (data.2 a n hit i fits).2, writeOrdinary a n hit i fits⟩

theorem verified_termination : requirements.termination := by
  intro p s base entry
  obtain ⟨trace, final, run, pc, bound, _, _, _, _, _, _⟩ := checked_native_granted entry
  have native := replay_native entry run
  refine ⟨final, trace, ⟨run, pc⟩, bound, native, ?_, ?_, ?_⟩
  · intro n u walked
    exact native.extension walked pc
  · intro n u walked short
    exact native.progress walked pc short
  · intro u other completed
    obtain ⟨sameTrace, sameState⟩ := replay_trace_unique entry run pc completed.1 completed.2
    exact ⟨sameState.symm, sameTrace.symm⟩

theorem verified_effects : requirements.effects := by
  intro p s base t trace entry completed
  obtain ⟨kept, _, outside, _, _⟩ := checked_completion_effects entry completed.1 completed.2
  exact ⟨kept, outside⟩


/-- The remaining cross-state observation obligation discharges all three
relational baseline fields without strengthening the caller assumptions. -/
theorem baseline_of_public_trace (publicTraceProof : requirements.publicTrace) : Equal requirements where
  reference := verified_reference
  abi := verified_abi
  memorySafety := verified_memory_safety
  termination := verified_termination
  concurrency := by
    constructor
    · intro p s base t trace entry completed phys observed
      obtain ⟨a, inTrace, same⟩ := observed
      exact ⟨a, checked_trace_footprint entry completed.1 completed.2 a inTrace, same⟩
    · intro p q s t base u trace first second same agreement completed
      obtain ⟨v, other, otherCompleted, _⟩ := verified_termination q t base second
      have traces := publicTraceProof p q s t base u v trace other first second same completed otherCompleted
      subst other
      exact ⟨v, otherCompleted, verified_reference q t base v trace second otherCompleted,
        (verified_effects q t base v trace second otherCompleted).2⟩
  publicTrace := publicTraceProof
  disclosure := by
    intro p q s t base u v a b first second same left right
    refine ⟨publicTraceProof p q s t base u v a b first second same left right, ?_⟩
    exact (checked_returned_bit_public first second same left.1 right.1 left.2 right.2).1
  timing := by
    intro latency p q s t base u v a b first second same left right
    exact congrArg (cost latency) (publicTraceProof p q s t base u v a b first second same left right)
  effects := verified_effects

end Discv5.CandidateInsert.RISCV64
