import Proofs.Discv5ShellReceiveMacOSArm64ReplayCleanup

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

variable {s t u v : State} {base stop api : Address} {exports : String → Address}
    {tr : List Observation} {process : ProcessView}

variable {req : ReceiveRequest} {reply : NativeReceive req} {abi lookup : ABICompletion}
    {mode : MacOSWait.WaitPlan} {poll : SocketPoll mode} {choices : PollCalls}

private theorem recv_image : receiveImport ∈ armImages :=
  List.getElem_mem (by decide : 18 < armImages.length)

theorem ReceivePrefix.recorded (h : ReceivePrefix base stop exports s tr t) : Recorded base stop exports s tr t := by
  obtain ⟨_,_,rfl,front,stub,_,_⟩ := h
  exact front.recorded.append (stub.recorded recv_image)

theorem ReceiveTail.recorded (h : ReceiveTail base stop exports process lookup s tr t) :
    Recorded base stop exports s tr t := by
  cases h with
  | @lookupError v _ _ _ _ front stub pc tail =>
    have member : errnoImport ∈ armImages := List.getElem_mem (by decide : 19 < armImages.length)
    exact ((front.recorded.append (stub.recorded member)).reply
      (.common .errnoPointer) pc lookup ⟨process.errnoAddress,v.mem⟩).append tail.recorded
  | endpoint front entry target link _ done tail =>
    exact (front.recorded.append ⟨_,Series.one (.endpoint target entry link done)⟩).append tail.recorded

theorem DatagramReplay.recorded (h : DatagramReplay base stop s exports process abi lookup reply tr t) :
    Recorded base stop exports s tr t := by
  obtain ⟨_,_,_,front,stub,pc,_,_,last,rfl⟩ := h
  exact ((front.recorded.append (stub.recorded recv_image)).reply (.common .receive) pc abi
    (receiveReturn process (datagramState s 8) reply)).append last.recorded

theorem PollPrefix.recorded (h : PollPrefix base stop exports s mode tr t) : Recorded base stop exports s tr t := by
  obtain ⟨_,_,_,rfl,front,stub,_⟩ := h
  have member : pollImport ∈ armImages := List.getElem_mem (by decide : 17 < armImages.length)
  exact front.recorded.append (stub.recorded member)

theorem PollExit.recorded (h : PollExit base stop exports s process abi lookup reply tr t) :
    Recorded base stop exports s tr t := by
  cases h <;> rename_i body <;> exact body.recorded

theorem SingleRun.recorded (h : SingleRun base stop exports s process choices poll reply tr t) :
    Recorded base stop exports s tr t := by
  obtain ⟨call,_,r,_,_,rfl,_,front,_,branch,last⟩ := h
  have pc : call.pc = exports "_poll" := by
    obtain ⟨_,_,_,_,_,_,pc,_⟩ := front
    exact pc
  exact ((front.recorded.reply (.common .poll) pc choices.poll r).append branch.recorded).append last.recorded

theorem CancelAfterPoll.recorded (h : CancelAfterPoll base stop exports s process poll abi tr t) :
    Recorded base stop exports s tr t := by
  obtain ⟨call,_,r,_,_,rfl,front,_,branch,last⟩ := h
  have pc : call.pc = exports "_poll" := by
    obtain ⟨_,_,_,_,_,_,pc,_⟩ := front
    exact pc
  exact ((front.recorded.reply (.common .poll) pc abi r).append branch.recorded).append last.recorded

end Discv5.ShellReceive.MacOS.ARM64
