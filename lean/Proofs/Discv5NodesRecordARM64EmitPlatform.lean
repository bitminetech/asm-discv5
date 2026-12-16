import Proofs.Discv5ActionARM64Run
import Proofs.Discv5NodesRecordARM64FindFrame

namespace Discv5.NodesRecord.ARM64
open Discv5.Baseline Arm64
open Discv5.Action.ARM64
open Discv5.NodeFind.ARM64 (keptMachine)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

theorem action_platform (checked : Equal Action.ARM64.requirements)
    (zero : Equal Zero.ARM64.requirements) {actual : Nat} {s t : State}
    {trace : Action.ARM64.Transcript} (entry : Action.ARM64.Entry actual s)
    (run : Action.ARM64.Completed s t trace) : keptMachine t = keptMachine s := by
  obtain ⟨z,events,_,_,unique⟩ := checked.termination actual s entry
  have prove {u : State} {tr : Action.ARM64.Transcript} (done : Action.ARM64.Completed s u tr)
      (stable : keptMachine u = keptMachine s) : keptMachine t = keptMachine s := by
    rw [(unique _ _ run).1,← (unique _ _ done).1]
    exact stable
  by_cases fits : Action.ARM64.size s ≤ available s
  · obtain ⟨child,ran,mem,pc,kept⟩ := zero_replay zero entry fits
    obtain ⟨write,ready⟩ := emit entry fits pc mem kept
    have forward := (Action.ARM64.prelude entry).append (reserve entry fits)
    have back := write.append (return_path entry ready)
    have result := Action.ARM64.Completed.appended forward rfl rfl ran back (returned_pc _ _)
    apply prove result
    have eq := congrArg keptMachine kept
    exact eq
  · have ready := reject_ready entry (Nat.lt_of_not_ge fits)
    exact prove (.rejected ((Action.ARM64.prelude entry).append (return_path entry ready)) (returned_pc _ _)) rfl

end Discv5.NodesRecord.ARM64
