import Proofs.Discv5ShellReceiveMacOSArm64DatagramMemory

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

omit h in
theorem guard {j : Loader} {checks : List Contract}
    (choice : GuardChoice (context i.s i.exports i.process) samples l j checks) :
    KeepsAll i a checks := by
  rcases choice with ⟨_,rfl⟩|⟨_,rfl⟩
  · exact .nil
  refine FrameList.cons ?_ .nil
  apply expects_keeps
  intro u reply _ ok
  rw [ok.2]

theorem contracts (g : Grants i) {checks : List Contract} (front : KeepsAll i a checks)
    (r : Response i samples)
    (sep : r.clear a) : KeepsAll i a (r.contracts checks) := by
  cases r with
  | single =>
    exact .append (.append front (.cons (h.single _ _ _ _) .nil)) (h.singleTail g _ _ _ _)
  | noQueue =>
    exact .append front (.append (h.acquired _ _ _)
      (.cons (lookup _ _) (.cons (restore _ _) .nil)))
  | registration => exact .append front (h.registered _ _ _ _ _ _)
  | pair _ _ r poll out _ udp =>
    cases poll with
    | socket =>
      exact .append (.append (FrameList.append front (h.polled _ _ _ _ _ _ _)) (h.released _ _ _)) (h.udp g _ _ _)
    | error =>
      exact .append (FrameList.append front (h.polled _ _ _ _ _ _ _)) (.cons (lookup _ _) (h.released _ _ _))
    | elapsed | unreliableQueue | pending | canceled =>
      exact .append (FrameList.append front (h.polled _ _ _ _ _ _ _)) (h.released _ _ _)
  | noSet => exact .append (FrameList.append front (h.polled _ _ _ _ _ _ _)) (h.noSet _ _ _ _ _ _ _)
  | selected _ _ r alloc result out udp =>
    cases result with
    | socket =>
      exact .append (.append (.append (FrameList.append front (h.polled _ _ _ _ _ _ _))
        (h.select _ _ sep _)) (h.heapReleased _ _ _ _ _)) (h.udp g _ _ _)
    | error =>
      exact .append (.append (FrameList.append front (h.polled _ _ _ _ _ _ _)) (h.select _ _ sep _))
        (.cons (lookup _ _) (h.heapReleased _ _ _ _ _))
    | queue | allocationError | pending | canceled =>
      exact .append (.append (FrameList.append front (h.polled _ _ _ _ _ _ _)) (h.select _ _ sep _))
        (h.heapReleased _ _ _ _ _)

end OutsideFixed

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
