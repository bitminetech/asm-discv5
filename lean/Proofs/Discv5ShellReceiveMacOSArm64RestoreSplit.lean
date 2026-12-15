import Proofs.Discv5ShellReceiveMacOSArm64ResponseContracts

namespace Discv5.ShellReceive.MacOS.ARM64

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


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {samples : ClockSamples} {due : Nat}

theorem ResponseData.restore_split (mode : samples.wait i.s = .timer due)
    (r : Response i samples) (lead : List Contract) :
    ∃ before abi after, r.contracts lead =
      before ++ restoreCheck (context i.s i.exports i.process) i.old abi :: after := by
  suffices h : ∃ abi, restoreCheck (context i.s i.exports i.process) i.old abi ∈ r.contracts lead by
    obtain ⟨abi,member⟩ := h
    obtain ⟨before,after,split⟩ := List.append_of_mem member
    exact ⟨before,abi,after,split⟩
  cases r with
  | single one =>
    rw [mode] at one
    rcases one with h|h <;> contradiction
  | noQueue _ _ abi =>
    exact ⟨abi.restore,by simp [ResponseData.contracts,failedOpenChecks]⟩
  | registration _ _ q reg =>
    refine ⟨q.abi.release.restore,?_⟩
    cases reg <;> simp [ResponseData.contracts,registrationFailureChecks,failureChecks,
      releaseChecks,detachChecks]
  | pair _ _ r poll =>
    refine ⟨r.abi.release.restore,?_⟩
    cases poll <;> simp [ResponseData.contracts,idlePairChecks,releaseChecks,detachChecks]
  | noSet _ _ r =>
    exact ⟨r.abi.release.restore,by simp [ResponseData.contracts,noSetChecks,detachChecks]⟩
  | selected _ _ r a result =>
    refine ⟨r.abi.release.restore,?_⟩
    cases result <;> simp [ResponseData.contracts,selectedIdleChecks,heapReleaseChecks,detachChecks]

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
