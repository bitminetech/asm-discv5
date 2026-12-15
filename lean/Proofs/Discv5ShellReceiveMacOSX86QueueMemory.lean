import Proofs.Discv5ShellReceiveMacOSX86SetMemory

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

variable {origin : Nat}

theorem acquired (old : CancelState) (abi : AcquireABI) (out : QueueOutput) :
    KeepsAll i a (queueChecks i.s i.process old abi out) :=
  .cons (h.disable _ _) (.cons (h.queue _ _) .nil)

theorem setup (old : CancelState) (abi : SetupABI) (out : QueueOutput) :
    KeepsAll i a (setupChecks i.s i.process old abi out) :=
  .append (.append (h.acquired _ _ _) (.cons (thread _) .nil))
    (.cons (restore _ _ _) .nil)

theorem released (old : CancelState) (q : Queue) (abi : ReleaseABI) :
    KeepsAll i a (releaseChecks i.s i.process old q abi) :=
  .append (.cons (mask _ _) (.cons (h.close _ _ _ _) .nil))
    (.cons (restore _ _ _) .nil)

theorem heapReleased (old : CancelState) (q : Queue) (p : Val)
    (f : Cleanup.FreeABI) (abi : ReleaseABI) :
    KeepsAll i a (heapReleaseChecks i.s i.process old q p f abi) :=
  .append (.cons (mask _ _) (.cons (h.free _ _) (.cons (h.close _ _ _ _) .nil)))
    (.cons (restore _ _ _) .nil)

theorem noSet (old : CancelState) (q : Queue) (choice : SetABI)
    (x : Val) (err : UInt32) (get : NativeVolatile) (abi : ReleaseABI) :
    KeepsAll i a (noSetChecks i.s i.process old q choice x err get abi) := by
  refine FrameList.append (.cons (allocateMask _ _) (.cons ?_ .nil))
    (.append (.cons (lookup _ _) .nil) (.cons (h.close _ _ _ _) (.cons (restore _ _ _) .nil)))
  apply expects_keeps
  intro u reply _ ok
  exact (ok.2 a).trans (h.errno _ _)

theorem registered (old : CancelState) (q : Queue) (abi : RegisterABI) (r : QueueOutput)
    {reg : Registration origin due} (out : RegisterOutput reg) :
    KeepsAll i a (registrationFailureChecks i.s i.process old q abi r out) := by
  refine FrameList.append (.append (h.setup _ _ _) (.cons (h.registration _ _ _) .nil)) ?_
  cases reg with
  | systemError => exact .cons (lookup _ _) (h.released _ _ _)
  | receiptError | queued | active => exact h.released _ _ _

theorem polled (old : CancelState) (q : Queue) (abi : PollABI) (r : QueueOutput)
    {reg : Registration origin due} (out : RegisterOutput reg)
    {poll : PairPollResult due origin} (o : PairOutput poll) :
    KeepsAll i a (pollChecks i.s i.process old q abi r out o) :=
  .append (h.setup _ _ _) (.cons (h.registration _ _ _) (.cons (h.pair _ _) .nil))

end OutsideFixed

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
