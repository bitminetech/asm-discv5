import Proofs.Discv5ShellReceiveMacOSArm64WaitFrame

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

variable {origin : Nat} {p : Address} {x y : BitVec 32}

omit h in
theorem bitmapData (sep : clearSet p x y a) (m : Memory) (data : List (BitVec 8))
    (size : data.length = bitmapBytes x y) :
    (m.writeBytes p data).cells a = m.cells a := by
  apply Discv5.Copy.ARM64.writeBytes_outside
  rintro ⟨j,hj,eq⟩
  rw [size] at hj
  exact sep j hj eq.symm

omit h in
theorem allocation (old : CancelState) (choice : SetABI) (sep : clearSet p x y a) :
    KeepsAll i a (setAllocationChecks (context i.s i.exports i.process) old choice p x y) := by
  refine FrameList.cons (mask _ _ _) (FrameList.cons ?_ FrameList.nil)
  apply expects_keeps
  intro u reply _ ok
  subst reply
  exact bitmapData sep u.mem (List.replicate _ 0) (List.length_replicate ..)

theorem selection (sep : clearSet p x y a) (abi : ABICompletion)
    {result : SelectCompletion due origin} (out : SelectOutput result) :
    Keeps i a (selectCheck (context i.s i.exports i.process) p x y abi out) := by
  apply expects_keeps
  intro u reply _ ok
  rw [ok.2.2]
  have write (fd timer : Bool) := bitmapData sep u.mem (selectedBytes x y fd timer)
    (by simp [selectedBytes])
  cases result with
  | error => exact h.errno _ _
  | socket timer => exact write true timer
  | queue => exact write false true
  | allocationError | pending | canceled => rfl

theorem select (old : CancelState) (abi : SelectABI)
    (sep : clearSet p x y a)
    {result : SelectCompletion due origin} (out : SelectOutput result) :
    KeepsAll i a (selectChecks (context i.s i.exports i.process) old abi p x y out) :=
  FrameList.append
    (FrameList.append (allocation _ _ sep) (FrameList.cons (selectEnable _ _) FrameList.nil))
    (FrameList.cons (h.selection sep _ _) FrameList.nil)

end OutsideFixed

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
