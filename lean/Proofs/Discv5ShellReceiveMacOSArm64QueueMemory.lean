import Proofs.Discv5ShellReceiveMacOSArm64SetMemory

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

variable {origin : Nat}

theorem acquired (old : CancelState) (abi : QueueABI) (out : QueueOutput) :
    KeepsAll i a (queueChecks (context i.s i.exports i.process) old abi out) :=
  .cons (h.disable _ _) (.cons (h.queue _ _) .nil)

theorem setup (old : CancelState) (abi : SetupABI) (out : QueueOutput) :
    KeepsAll i a (setupChecks (context i.s i.exports i.process) old abi out) :=
  .append (h.acquired _ _ _) (.cons (thread _) (.cons (enable _ _) .nil))

theorem released (old : CancelState) (q : Queue) (abi : ReleaseABI) :
    KeepsAll i a (releaseChecks (context i.s i.exports i.process) old q abi) :=
  .cons (mask _ _ _) (.cons (h.close _ _ _ _) (.cons (restore _ _) .nil))

theorem heapReleased (old : CancelState) (q : Queue) (p : Address)
    (f : Cleanup.FreeABI) (abi : ReleaseABI) :
    KeepsAll i a (heapReleaseChecks (context i.s i.exports i.process) old q p f abi) :=
  .cons (mask _ _ _) (.cons (h.free _ _) (.cons (h.close _ _ _ _) (.cons (restore _ _) .nil)))

theorem noSet (old : CancelState) (q : Queue) (choice : SetABI)
    (words : Nat) (err : UInt32) (get : ABICompletion) (abi : ReleaseABI) :
    KeepsAll i a (noSetChecks (context i.s i.exports i.process) old q choice words err get abi) := by
  refine FrameList.append (.cons (mask _ _ _) (.cons ?_ .nil))
    (.append (.cons (lookup _ _) .nil) (.cons (h.close _ _ _ _) (.cons (restore _ _) .nil)))
  apply expects_keeps
  intro u reply _ ok
  subst reply
  exact h.errno _ _

theorem registered (old : CancelState) (q : Queue) (abi : TimerABI) (r : QueueOutput)
    (reg : Registration origin due) (out : RegisterOutput reg) :
    KeepsAll i a (registrationFailureChecks (context i.s i.exports i.process) old q abi r reg out) := by
  refine FrameList.append (.append (h.setup _ _ _) (.cons (h.registration _ _ _) .nil)) ?_
  cases reg with
  | systemError => exact .cons (lookup _ _) (h.released _ _ _)
  | receiptError | queued | active => exact h.released _ _ _

theorem polled (old : CancelState) (abi : TimerABI) (r : QueueOutput)
    (reg : Registration origin due) (out : RegisterOutput reg) (wait : ABICompletion)
    {poll : PairPollResult due origin} (o : PairOutput poll) :
    KeepsAll i a (pollChecks (context i.s i.exports i.process) old abi r reg out wait o) :=
  .append (h.setup _ _ _) (.cons (h.registration _ _ _) (.cons (h.pair _ _) .nil))

end OutsideFixed

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
