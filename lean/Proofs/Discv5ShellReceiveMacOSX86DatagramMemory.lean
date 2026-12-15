import Proofs.Discv5ShellReceiveMacOSX86QueueMemory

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

variable {a : Val}

namespace OutsideFixed

variable (h : OutsideFixed i a)
include h

theorem outside : Outside i.s i.process a := by
  have first := h.ordinary intelImages[0] (List.getElem_mem (by decide : 0 < intelImages.length))
  refine ⟨h.stack,h.link,?_,?_,h.error,h.handler⟩
  · simpa only [BitVec.sub_sub, show (8:Val)+8=16 from rfl] using first.index
  · simpa only [BitVec.sub_sub, show (8:Val)+16=24 from rfl] using first.cookie

theorem datagram (g : Loans i) (abi : NativeVolatile) (reply : NativeReceive i.req) :
    Keeps i a (receiveCheck i.s i.process abi reply) := by
  apply expects_keeps
  intro u result arg ok
  exact (ok.2.2 a).trans (receive_changes arg g.entry.start.layout.size reply ⟨h.outside,h.output⟩)

theorem endpointFrame : Keeps i a (endpointCheck i.s) := by
  intro u act ys v ok run
  have away : act.apart i.s.rip a := by
    unfold endpointCheck at ok
    rw [ok]
    exact h.endpoint
  cases run with
  | native => cases ok
  | endpoint pc entry link done =>
    rw [← pc,← link] at done
    let child := _root_.X86_64.MacOS.discv5_shell_endpoint.equal
    exact (child.memorySafety _ _ _ _ entry done).2 a away.2.2.1

theorem udp (g : Loans i) (abi get : NativeVolatile) (reply : NativeReceive i.req) :
    KeepsAll i a (datagramChecks i.s i.process abi get reply) := by
  refine FrameList.cons (h.datagram g _ _) (.cons ?_ .nil)
  cases reply.reply with
  | failed => exact lookup _ _
  | transferred | oversized => exact h.endpointFrame

theorem singleTail (g : Loans i) {mode : MacOSWait.WaitPlan} (poll : SocketPoll mode)
    (abi get : NativeVolatile) (reply : NativeReceive i.req) :
    KeepsAll i a (singleTailChecks i.s i.process poll abi get reply) := by
  cases poll with
  | error => exact .cons (lookup _ _) .nil
  | ready => exact h.udp g _ _ _
  | timeout | pending | canceled => exact .nil

end OutsideFixed

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
