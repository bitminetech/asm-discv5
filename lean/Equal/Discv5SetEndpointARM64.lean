import Requirements.Discv5SetEndpointARM64
import Proofs.Discv5SetEndpointARM64RawCompleted
import Proofs.Discv5SetEndpointARM64PeerPatch
import Proofs.Discv5SetEndpointARM64X18Native

namespace Discv5.SetEndpoint.ARM64
open Arm64 Discv5.Baseline

theorem _root_.ARM64.discv5_set_endpoint.equal : Equal requirements := by
  constructor
  · intro s t events entry done
    exact ⟨(checked_completed entry done).result, raw_completed entry done⟩
  · intro s t events entry done
    exact ⟨done.2.2, done.2.1, (checked_completed entry done).abi.1,
      (checked_completed entry done).abi.2, fun n u segment => completed_native_prefix_x18 entry done segment⟩
  · intro s t events entry done
    exact ⟨(all_retirements_granted entry done).1, (all_retirements_granted entry done).2,
      (checked_completed entry done).result.2.2.2.perms⟩
  · exact fun s entry => actual_native_bounded_progress entry
  · constructor
    · intro s t u events n entry done segment peer byte outside
      exact native_peer_patch_at_prefix entry done segment peer byte outside
    · exact fun s u t v left right separate es eu first second =>
        disjoint_retirements separate es eu first second
  · exact fun s u t v events other es eu same first second => same_public_trace es eu same first second
  · intro s u t v events other es eu same first second
    exact ⟨same_public_trace es eu same first second, same_public_status es eu same first second,
      (checked_completed es first).result.2.2.2.outside, (checked_completed eu second).result.2.2.2.outside⟩
  · exact fun charge s u t v events other es eu same first second =>
      same_public_timing charge es eu same first second
  · intro s t events _ done
    have h := checked_effects done
    exact h

end Discv5.SetEndpoint.ARM64
