import Proofs.Discv5ShellReceiveMacOSArm64ClockStage

namespace Discv5.ShellReceive.MacOS.ARM64

variable {watch : BitVec 64 → Prop}

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.ShellNow.ARM64.System (sitePC)

namespace Timer

variable {c : Context} {s t : State} {n : Nat} {op : NativeService} {site : Service.Site n op}
    {arg : Request} {abi : ABICompletion} {r : ServiceReturn} {tr : List Observation} {l : Loader}


variable {api : Address} {exports : String → Address} {p : ProcessView}
    {samples : ClockSamples} {trace : Trace} {u w : State} {start : StartTrace}

def GuardChoice (c : Context) (samples : ClockSamples) (l k : Loader)
    (checks : List Contract) : Prop :=
  (k = l ∧ checks = []) ∨
  (k = l.advance c continuousImport ∧ checks = [continuousCheck c samples.continuous])

theorem decision_stage (front : StartRun s api exports samples start u)
    (pre : BeforeImport s exports api samples trace w)
    (finish : Active (context s exports p) u)
    (current : LoadedAt (context s exports p) (afterScale s w samples) l)
    (area : LoadArea watch (context s exports p)) :
    let c := context s exports p
    ∃ k checks, GuardChoice c samples l k checks ∧
      Stage watch c (afterScale s w samples) u l k 39 checks := by
  obtain ⟨v,_,clock,_,_,_,_,scale,last⟩ := front
  have first := scale_stage (start := start) pre clock scale current area
  split at last
  · have next := future_stage last finish first.loaded area
    exact ⟨_,_,.inr ⟨rfl,rfl⟩,first.append next⟩
  · obtain ⟨_,rfl⟩ := last
    exact ⟨l,[],.inl ⟨rfl,rfl⟩,first.widen (by decide)⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
