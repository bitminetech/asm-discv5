import Proofs.Discv5ShellReceiveMacOSX86NativeFrame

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

open Discv5.Bucket.X86_64 (writeN_outside)

theorem receipt (m : Mem) (r : Kevent64Receipt) :
    (Kevent64Receipt.store r m (sp i.s+64)).read a = m.read a := by
  unfold Kevent64Receipt.store
  simp only [BitVec.add_assoc]
  refine (writeN_outside _ _ _ _ 8 (h.stackPart 104 8 (by decide))).trans ?_
  refine (writeN_outside _ _ _ _ 8 (h.stackPart 96 8 (by decide))).trans ?_
  refine (writeN_outside _ _ _ _ 8 (h.stackPart 88 8 (by decide))).trans ?_
  refine (writeN_outside _ _ _ _ 8 (h.stackPart 80 8 (by decide))).trans ?_
  refine (writeN_outside _ _ _ _ 4 (h.stackPart 76 4 (by decide))).trans ?_
  refine (writeN_outside _ _ _ _ 2 (h.stackPart 74 2 (by decide))).trans ?_
  refine (writeN_outside _ _ _ _ 2 (h.stackPart 72 2 (by decide))).trans ?_
  exact writeN_outside _ _ _ _ 8 (h.stackPart 64 8 (by decide))

theorem registration (q : Queue) {reg : Registration origin due}
    (out : RegisterOutput reg) (abi : NativeVolatile) :
    Keeps i a (registerCheck i.s i.process q out abi) := by
  apply expects_keeps
  intro u reply _ ok
  refine (ok.2 a).trans ?_
  cases reg with
  | systemError => exact h.errno _ _
  | receiptError | queued | active => exact h.receipt _ _

theorem report (m : Mem) (x y : BitVec 16) :
    (reported i.s m x y).read a = m.read a := by
  unfold reported writePairPoll
  simp only [BitVec.add_assoc]
  refine (writeN_outside _ _ _ _ 2 (h.stackPart 166 2 (by decide))).trans ?_
  exact writeN_outside _ _ _ _ 2 (h.stackPart 158 2 (by decide))

theorem pair {poll : PairPollResult due origin} (out : PairOutput poll) (abi : NativeVolatile) :
    Keeps i a (pairCheck i.s i.process out abi) := by
  apply expects_keeps
  intro u reply _ ok
  refine (ok.2 a).trans ?_
  cases poll with
  | error => exact h.errno _ _
  | socket | elapsed | unreliableQueue => exact h.report _ _ _
  | pending | canceled => rfl

theorem single (mode : MacOSWait.WaitPlan) (abi : NativeVolatile) (out : PollOutput) :
    Keeps i a (singleCheck i.s i.process mode abi out) := by
  apply expects_keeps
  intro u reply _ ok
  refine (ok.2.2 a).trans ((h.errno _ _).trans ?_)
  exact writeN_outside _ _ _ _ 2 (h.stackPart 158 2 (by decide))

end OutsideFixed

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
