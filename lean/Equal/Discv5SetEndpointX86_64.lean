import Requirements.Discv5SetEndpointX86_64
import Proofs.Discv5SetEndpointX86_64PublicResult
import Proofs.Discv5SetEndpointX86_64CheckedWrapper

namespace X86_64.discv5_set_endpoint
open X86 Discv5.Baseline Discv5.SetEndpoint.X86_64
set_option maxRecDepth 7000
set_option maxHeartbeats 3000000

theorem equal : Equal requirements := by
  constructor
  · intro g s t events entry done
    exact ⟨completed_result entry done,(completed_raw entry done).2.2⟩
  · intro g s t events entry done
    exact ⟨done.2.1,done.2.2,(completed_raw entry done).1,(completed_raw entry done).2.1,completed_extras entry done⟩
  · intro g s t events entry done
    exact ⟨completed_granted entry done, fun n mid prior => completed_stack_condition entry done prior⟩
  · exact fun g s entry => native_termination entry
  · constructor
    · intro g s t u events n entry done prior peer byte outside
      exact completed_exact_observed_peer_suffix entry done prior outside
    · exact fun g h s u t v left right separate es eu first second =>
        completed_contexts_disjoint separate es eu first second
  · exact fun g h s u t v events other es eu same first second => same_public_trace es eu same first second
  · intro g h s u t v events other es eu same first second
    exact ⟨same_public_trace es eu same first second,same_public_status es eu same first second,
      (completed_result es first).2.2.2,(completed_result eu second).2.2.2⟩
  · intro charge g h s u t v events other es eu same first second
    rw [same_public_trace es eu same first second]
  · exact fun g s t events entry done => completed_extras entry done

end X86_64.discv5_set_endpoint
