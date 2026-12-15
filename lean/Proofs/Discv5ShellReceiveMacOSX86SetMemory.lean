import Proofs.Discv5ShellReceiveMacOSX86WaitFrame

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

variable {origin : Nat} {p : Val} {x y : Val}

omit h in
theorem bitmapData (sep : clearSet p x y a) (m : Mem) (data : Nat → BitVec 8) :
    (copyOut p data (bitmapBytes x y) m).read a = m.read a :=
  copy_outside _ _ _ _ _ sep

omit h in
theorem allocation (old : CancelState) (choice : SetABI) (sep : clearSet p x y a) :
    KeepsAll i a (setAllocationChecks i.s i.process old choice p x y) := by
  refine FrameList.cons (allocateMask _ _) (FrameList.cons ?_ FrameList.nil)
  apply expects_keeps
  intro u reply _ ok
  exact (ok.2 a).trans (bitmapData sep u.mem (fun _ => 0))

theorem selection (old : CancelState) (q : Queue) (sep : clearSet p x q.fd.toBitVec a) (abi : NativeVolatile)
    {result : SelectCompletion due origin} (out : SelectOutput result) :
    Keeps i a (selectCheck i.s i.process old q p x abi out) := by
  apply expects_keeps
  intro u reply _ ok
  refine (ok.2.2 a).trans ?_
  have write (fd timer : Bool) := bitmapData sep u.mem (selectByte x.toNat q.fd.toBitVec.toNat fd timer)
  cases result with
  | error => exact h.errno _ _
  | socket timer => exact write true timer
  | queue => exact write false true
  | allocationError | pending | canceled => rfl

theorem select (old : CancelState) (q : Queue) (choice : SetABI) (abi : SelectABI)
    (sep : clearSet p x q.fd.toBitVec a)
    {result : SelectCompletion due origin} (out : SelectOutput result) :
    KeepsAll i a (selectChecks i.s i.process old q choice abi p x out) :=
  FrameList.append
    (FrameList.append (allocation _ _ sep) (FrameList.cons (restore _ _ _) FrameList.nil))
    (FrameList.cons (h.selection _ _ sep _ _) FrameList.nil)

end OutsideFixed

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
