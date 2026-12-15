import Proofs.Discv5ShellReceiveMacOSArm64NativeFrame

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

theorem receipt (m : Memory) (r : Kevent64Receipt) :
    (registrationBytes r m (savedBase i.s+112)).cells a = m.cells a := by
  apply (receipt_changes _ _ _).cells
  rintro ⟨j,hj,eq⟩
  exact h.stackPart 112 48 (by decide) j hj eq.symm

theorem registration (fd : BitVec 32) {reg : Registration origin due}
    (out : RegisterOutput reg) (abi : ABICompletion) :
    Keeps i a (expects (.common .armQueue)
      (timerRequest (context i.s i.exports i.process) fd) (savedBase i.s) (sitePC i.s.pc 78) abi
      (fun dest reply => reply = registerReply (context i.s i.exports i.process) dest reg out)) := by
  apply expects_keeps
  intro u reply _ ok
  subst reply
  cases reg with
  | systemError => exact h.errno _ _
  | receiptError | queued | active => exact h.receipt _ _

theorem report (m : Memory) (x y : BitVec 16) :
    (reported (context i.s i.exports i.process) m x y).cells a = m.cells a := by
  refine (half_outside _ y (h.stackPart 214 2 (by decide))).trans ?_
  exact half_outside _ x (h.stackPart 206 2 (by decide))

theorem pair {poll : PairPollResult due origin} (out : PairOutput poll) (abi : ABICompletion) :
    Keeps i a (pairCheck (context i.s i.exports i.process) out abi) := by
  apply expects_keeps
  intro u reply _ ok
  subst reply
  cases poll with
  | error => exact h.errno _ _
  | socket | elapsed | unreliableQueue => exact h.report _ _ _
  | pending | canceled => rfl

theorem single (fd : BitVec 32) (mode : MacOSWait.WaitPlan) (abi : ABICompletion) (out : PollOutput) :
    Keeps i a (singleCheck (context i.s i.exports i.process) fd mode abi out) := by
  apply expects_keeps
  intro u reply _ ok
  rw [ok.2]
  refine (h.errno _ _).trans ?_
  exact half_outside _ _ (h.stackPart 206 2 (by decide))

end OutsideFixed

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
