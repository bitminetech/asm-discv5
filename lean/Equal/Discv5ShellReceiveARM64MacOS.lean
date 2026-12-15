import Requirements.Discv5ShellReceiveARM64MacOS

namespace Discv5.ShellReceive.MacOS.ARM64.Timer.Exchange

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation)
open Discv5.ShellReceive (Event)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

private theorem all_returns {post : Postcondition}
    (prove : ∀ {i l samples} {r : Response i samples} {tr xs schedule t event},
      Outcome r l tr xs schedule t event → post i l samples r tr xs schedule t event) :
    ForResponses post := by
  intro i l samples r entry heap
  obtain ⟨tr,xs,schedule,t,event,result⟩ := entry.outcome r heap
  obtain ⟨path,last,_,_,determinate,_,_⟩ := result.execution.1
  refine ⟨tr,xs,schedule,t,event,result.interaction,result.receipts,path,last,?_⟩
  intro other ys v run endPC
  obtain ⟨before,clock,rfl,rfl⟩ := determinate.1 _ _ _ run endPC
  exact ⟨⟨before,clock,rfl⟩,rfl,prove result⟩

private theorem compare_runs {post : ∀ (_ : Address → Prop), Trace → Trace →
    List Observation → List Observation → State → State → Prop}
    (prove : ∀ {hidden tr other xs ys t v}, SameTrace tr other xs ys →
      PrivateDifference hidden t v → post hidden tr other xs ys t v) : Compare post := by
  apply all_returns
  intro i l samples r tr xs schedule t event result hidden inside seed input changed same other ys v run last
  obtain ⟨trace,privateBytes,_⟩ :=
    (result.execution.2 hidden inside seed input changed same).2 other ys v run last
  exact prove trace privateBytes

theorem equal : Equal requirements := by
  constructor
  · exact all_returns fun h => ⟨h.abi.status,h.image,h.reference,h.expiry⟩
  · exact all_returns fun h => h.abi
  · exact all_returns fun h => ⟨h.execution.1.2.2.2.2.2.2,h.memory,h.start⟩
  · constructor
    · intro i l samples r entry heap
      obtain ⟨tr,xs,schedule,t,event,h⟩ := entry.outcome r heap
      exact ⟨tr,xs,schedule,t,event,h,h.execution.1.2.2.1,h.execution.1.2.2.2.2.1⟩
    · intro i l samples p entry heap
      exact entry.awaiting p heap
  · exact all_returns fun h => h.execution.1.2.2.2.2.2.1
  · exact compare_runs fun trace _ => trace
  · exact compare_runs fun _ kept => kept
  · exact compare_runs fun trace _ => trace.timing
  · exact all_returns fun h => ⟨h.receipts,h.retained,h.resources,h.restore⟩

end Discv5.ShellReceive.MacOS.ARM64.Timer.Exchange

theorem ARM64.MacOS.discv5_shell_receive.equal :
    Discv5.Baseline.Equal Discv5.ShellReceive.MacOS.ARM64.Timer.Exchange.requirements :=
  Discv5.ShellReceive.MacOS.ARM64.Timer.Exchange.equal
