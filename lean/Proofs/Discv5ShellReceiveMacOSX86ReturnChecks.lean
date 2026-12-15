import Proofs.Discv5ShellReceiveMacOSX86DatagramMemory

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

theorem contracts (g : Loans i) (r : Response i c)
    (sep : r.clear a) : KeepsAll i a r.contracts := by
  cases r with
  | single =>
    exact .append (.cons (h.single _ _ _) .nil) (h.singleTail g _ _ _ _)
  | noQueue =>
    exact .append (h.acquired _ _ _)
      (.cons (lookup _ _) (.cons (restore _ _ _) .nil))
  | registration => exact h.registered _ _ _ _ _
  | pair _ _ r poll out _ udp =>
    cases poll with
    | socket =>
      exact .append (.append (h.polled _ _ _ _ _ _) (h.released _ _ _)) (h.udp g _ _ _)
    | error =>
      exact .append (h.polled _ _ _ _ _ _) (.cons (lookup _ _) (h.released _ _ _))
    | elapsed | unreliableQueue | pending | canceled =>
      exact .append (h.polled _ _ _ _ _ _) (h.released _ _ _)
  | noSet => exact .append (h.polled _ _ _ _ _ _) (h.noSet _ _ _ _ _ _ _)
  | selected _ _ r alloc result out udp =>
    cases result with
    | socket =>
      exact .append (.append (.append (h.polled _ _ _ _ _ _)
        (h.select _ _ _ _ sep _)) (h.heapReleased _ _ _ _ _)) (h.udp g _ _ _)
    | error =>
      exact .append (.append (h.polled _ _ _ _ _ _) (h.select _ _ _ _ sep _))
        (.cons (lookup _ _) (h.heapReleased _ _ _ _ _))
    | queue | allocationError | pending | canceled =>
      exact .append (.append (h.polled _ _ _ _ _ _) (h.select _ _ _ _ sep _))
        (h.heapReleased _ _ _ _ _)

end OutsideFixed

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
