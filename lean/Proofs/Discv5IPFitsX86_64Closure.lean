import Proofs.Discv5IPFitsX86_64FrameEffects
import Proofs.Discv5IPFitsX86_64Concurrency

namespace Discv5.IPFits.X86_64

open X86 Discv5.Baseline

/-- All baseline obligations follow once equal public inputs yield equal traces. -/
theorem equal_from_public_trace
    (sameTrace : ∀ ga gb a b af bf ta tb, Entry ga a → Entry gb b → PublicEq a b →
      Completed a af ta → Completed b bf tb → ta = tb) : EqualStatement := by
  constructor
  · exact fun _ _ _ _ entry run => reference_result entry run
  · intro g s t trace entry run
    obtain ⟨sp, regs, _⟩ := completed_frame entry run
    exact ⟨run.2, sp, completed_running entry run, regs, completed_core_frame entry run⟩
  · intro g s t trace entry run
    exact ⟨completed_grants entry run, (completed_frame entry run).2.2⟩
  · exact fun _ _ entry => bounded_termination entry
  · intro ga gb a b af bf ta tb ea eb separate ra rb
    exact concurrent_from_grants ea eb separate ra rb (completed_grants ea ra) (completed_grants eb rb)
  · intro ga gb a b af bf ta tb ea eb same ra rb
    exact ⟨sameTrace ga gb a b af bf ta tb ea eb same ra rb, ra.2.trans (same.continuation.trans rb.2.symm)⟩
  · intro ga gb a b af bf ta tb ea eb same ra rb
    exact disclosure_from_trace ea eb same ra rb (sameTrace ga gb a b af bf ta tb ea eb same ra rb)
  · intro cost ga gb a b af bf ta tb ea eb same ra rb
    exact timing_from_trace cost (sameTrace ga gb a b af bf ta tb ea eb same ra rb)
  · exact fun _ _ _ _ entry run => completed_effects entry run

end Discv5.IPFits.X86_64
