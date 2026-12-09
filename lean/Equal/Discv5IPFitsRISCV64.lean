import Requirements.Discv5IPFitsRISCV64
import Proofs.Discv5IPFitsRISCV64Public

namespace Discv5.IPFits.RISCV64
open Discv5.Baseline

theorem equal : Equal requirements where
  reference := by
    intro p s base t trace entry done
    exact (completed_exact entry done.1 done.2).2.1
  abi := by
    intro p s base t trace entry done
    exact ⟨done.2, (completed_exact entry done.1 done.2).2.2⟩
  memorySafety := by
    intro p s base t trace entry done
    refine ⟨(completed_exact entry done.1 done.2).1, ?_⟩
    intro e member
    exact ⟨replay_events_granted entry done.1 e member, replay_fetch_granted entry done.1 e member,
      replay_executed_events done.1 e member⟩
  termination := by
    intro p s base entry
    exact native_bounded_progress entry
  concurrency := by
    intro p q a b au bu baseA baseB n m ea eb sep ra rb
    exact native_prefixes_no_physical_conflict ea eb sep ra rb
  publicTrace := by
    intro p q a b baseA baseB af bf ta tb ea eb same ra rb
    exact completed_public_trace ea eb same ra.1 rb.1 ra.2 rb.2
  disclosure := by
    intro p q a b baseA baseB af bf ta tb ea eb same ra rb
    exact ⟨completed_public_trace ea eb same ra.1 rb.1 ra.2 rb.2,
      public_completed_result ea eb same.toPublicInputs ra.1 rb.1 ra.2 rb.2⟩
  timing := by
    intro latency p q a b baseA baseB af bf ta tb ea eb same ra rb
    rw [completed_public_trace ea eb same ra.1 rb.1 ra.2 rb.2]
  effects := by
    constructor
    · intro p s base t trace entry done
      exact (completed_exact entry done.1 done.2).1
    · intro p s base u n entry run
      exact native_prefix_complete_grants entry run

end Discv5.IPFits.RISCV64

theorem RISCV64.discv5_ip_fits.equal :
    Discv5.Baseline.Equal Discv5.IPFits.RISCV64.requirements :=
  Discv5.IPFits.RISCV64.equal
