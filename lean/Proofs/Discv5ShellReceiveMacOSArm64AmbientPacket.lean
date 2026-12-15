import Proofs.Discv5ShellReceiveMacOSArm64AmbientStart
import Proofs.Discv5ShellReceiveMacOSArm64RestoreCancelExit

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

variable {s t u v : State} {base stop api : Address} {exports : String → Address}
    {tr : List Observation} {process : ProcessView}

variable {req : ReceiveRequest} {reply : NativeReceive req} {abi lookup : ABICompletion}
    {mode : MacOSWait.WaitPlan} {poll : SocketPoll mode} {choices : PollCalls}

private theorem recv_image : receiveImport ∈ armImages :=
  List.getElem_mem (by decide : 18 < armImages.length)

theorem ReceivePrefix.ambient (h : ReceivePrefix base stop exports s tr t) : Ambient s t := by
  obtain ⟨_,_,_,front,stub,_,_⟩ := h
  exact front.ambient.trans (stub.ambient recv_image)

theorem ReceiveTail.ambient (h : ReceiveTail base stop exports process lookup s tr t) :
    Ambient s t := by
  cases h with
  | @lookupError v _ _ _ _ front stub _ tail =>
    have member : errnoImport ∈ armImages := List.getElem_mem (by decide : 19 < armImages.length)
    have ret := native_ambient {lookup with value := process.errnoAddress} (atErrno base exports v) v.mem
    exact front.ambient.trans ((stub.ambient member).trans (ret.trans tail.ambient))
  | endpoint front grant target link _ done tail =>
    exact front.ambient.trans ((endpoint_ambient grant target link done).trans tail.ambient)

theorem DatagramReplay.ambient (h : DatagramReplay base stop s exports process abi lookup reply tr t) :
    Ambient s t := by
  obtain ⟨_,_,_,front,stub,_,_,_,last,_⟩ := h
  have ret := resume_ambient (atReceive base exports (datagramState s 8)) abi
    (receiveReturn process (datagramState s 8) reply)
  exact front.ambient.trans ((stub.ambient recv_image).trans (ret.trans last.ambient))

theorem PollPrefix.ambient (h : PollPrefix base stop exports s mode tr t) : Ambient s t := by
  obtain ⟨_,_,_,_,front,stub,_⟩ := h
  have member : pollImport ∈ armImages := List.getElem_mem (by decide : 17 < armImages.length)
  exact front.ambient.trans (stub.ambient member)

theorem PollExit.ambient (h : PollExit base stop exports s process abi lookup reply tr t) :
    Ambient s t := by
  cases h <;> rename_i body <;> exact body.ambient

theorem SingleRun.ambient (h : SingleRun base stop exports s process choices poll reply tr t) :
    Ambient s t := by
  obtain ⟨call,_,r,_,_,_,_,front,_,branch,last⟩ := h
  exact front.ambient.trans ((resume_ambient call choices.poll r).trans (branch.ambient.trans last.ambient))

theorem CancelAfterPoll.ambient (h : CancelAfterPoll base stop exports s process poll abi tr t) :
    Ambient s t := by
  obtain ⟨call,_,r,_,_,_,front,_,branch,last⟩ := h
  exact front.ambient.trans ((resume_ambient call abi r).trans (branch.ambient.trans last.ambient))

end Discv5.ShellReceive.MacOS.ARM64
