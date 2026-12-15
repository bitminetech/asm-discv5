import Proofs.Discv5ShellReceiveMacOSX86ResponseContracts

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

theorem ResponseData.restore_split (mode : waitPlan i.s c = .timer due)
    (r : Response i c) :
    ∃ before abi after, r.contracts =
      before ++ restoreCheck i.s i.process 640 i.old abi :: after := by
  suffices h : ∃ abi, restoreCheck i.s i.process 640 i.old abi ∈ r.contracts by
    obtain ⟨abi,member⟩ := h
    obtain ⟨before,after,split⟩ := List.append_of_mem member
    exact ⟨before,abi,after,split⟩
  cases r with
  | single one =>
    rw [mode] at one
    rcases one with h|h <;> contradiction
  | noQueue _ _ abi =>
    exact ⟨abi.restore,by simp [ResponseData.contracts,failedOpenChecks]⟩
  | registration _ _ q abi reg =>
    refine ⟨abi.release.restore,?_⟩
    cases reg <;> simp [ResponseData.contracts,registrationFailureChecks,failureChecks,
      releaseChecks]
  | pair _ _ r poll =>
    refine ⟨r.abi.release.restore,?_⟩
    cases poll <;> simp [ResponseData.contracts,idlePairChecks,releaseChecks]
  | noSet _ _ r =>
    exact ⟨r.abi.release.restore,by simp [ResponseData.contracts,noSetChecks,unmaskedChecks]⟩
  | selected _ _ r a result =>
    refine ⟨r.abi.release.restore,?_⟩
    cases result <;> simp [ResponseData.contracts,selectedIdleChecks,heapReleaseChecks]

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
