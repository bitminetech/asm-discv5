import Proofs.Discv5ShellReceiveMacOSArm64QueueMemory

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

variable {a : Address}

namespace OutsideFixed

variable (h : OutsideFixed i a)
include h

theorem datagram (g : Grants i) (abi : ABICompletion) (reply : NativeReceive i.req) :
    Keeps i a (receiveCheck (context i.s i.exports i.process) abi reply) := by
  apply expects_keeps
  intro u result arg ok
  rw [ok.2]
  apply (receive_changes arg g.buffers.size reply).cells
  rintro ((⟨j,hj,eq⟩|⟨j,hj,eq⟩)|⟨j,hj,eq⟩)
  · exact h.stack j hj eq.symm
  · exact h.error j hj eq.symm
  exact h.output j hj eq.symm

theorem endpointFrame : Keeps i a (endpointCheck (context i.s i.exports i.process)) := by
  intro u act ys v ok run
  have away : act.apart i.s.pc a := by
    unfold endpointCheck at ok
    rw [ok]
    exact h.endpoint
  cases run with
  | native => cases ok
  | endpoint pc entry link done =>
    rw [← pc,← link] at done
    let child := _root_.ARM64.MacOS.discv5_shell_endpoint.equal
    apply (child.memorySafety _ _ _ entry done).2.1
    rintro ⟨j,hj,eq⟩
    exact away.2.2 j hj eq.symm

theorem udp (g : Grants i) (abi get : ABICompletion) (reply : NativeReceive i.req) :
    KeepsAll i a (datagramChecks (context i.s i.exports i.process) abi get reply) := by
  refine FrameList.cons (h.datagram g _ _) (.cons ?_ .nil)
  cases reply.reply with
  | failed => exact lookup _ _
  | transferred | oversized => exact h.endpointFrame

theorem singleTail (g : Grants i) {mode : MacOSWait.WaitPlan} (poll : SocketPoll mode)
    (abi get : ABICompletion) (reply : NativeReceive i.req) :
    KeepsAll i a (singleTailChecks (context i.s i.exports i.process) poll abi get reply) := by
  cases poll with
  | error => exact .cons (lookup _ _) .nil
  | ready => exact h.udp g _ _ _
  | timeout | pending | canceled => exact .nil

end OutsideFixed

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
