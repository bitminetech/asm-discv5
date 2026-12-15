import Proofs.Discv5ShellReceiveMacOSX86FrameRules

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

theorem errno (m : Mem) (val : UInt32) :
    (setErrno i.process m val).read a = m.read a :=
  Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 4 h.error

theorem stackPart (off width : Nat) (fit : off+width ≤ 216) :
    ApartBytes (sp i.s+BitVec.ofNat 64 off) a width :=
  part_frame h.stack _ _ fit

theorem disable (old : CancelState) (abi : NativeVolatile) :
    Keeps i a (disableCheck i.s i.process old abi) := by
  apply expects_keeps
  intro u reply _ ok
  refine (ok.2 a).trans ?_
  unfold setCancelReturn
  split
  · rfl
  exact Discv5.Bucket.X86_64.writeN_outside _ _ _ _ 4 (h.stackPart 168 4 (by decide))

omit h in
theorem lookup (pc : Nat) (abi : NativeVolatile) :
    Keeps i a (lookupCheck i.s i.process pc abi) := by
  apply expects_keeps
  intro u reply _ ok
  exact ok.2 a

omit h in
theorem thread (abi : NativeVolatile) :
    Keeps i a (threadCheck i.s i.process abi) := by
  apply expects_keeps
  intro u reply _ ok
  exact ok.2 a

theorem queue (r : QueueOutput) (abi : NativeVolatile) :
    Keeps i a (queueCheck i.s i.process r abi) := by
  apply expects_keeps
  intro u reply _ ok
  exact (ok.2 a).trans (h.errno _ _)

theorem close (fd : UInt32) (link : Val) (abi : NativeVolatile) (r : Cleanup.CloseResult) :
    Keeps i a (closeCheck i.s i.process fd link abi r) := by
  apply expects_keeps
  intro u reply _ ok
  exact (ok.2 a).trans (h.errno _ _)

theorem free (p : Val) (free : Cleanup.FreeABI) :
    Keeps i a (freeCheck i.s i.process p free) := by
  apply expects_keeps
  intro u reply _ ok
  exact (ok.2 a).trans (h.errno _ _)

omit h in
theorem mask (old : CancelState) (abi : NativeVolatile) :
    Keeps i a (maskCheck i.s i.process old abi) := by
  apply expects_keeps
  intro u reply _ ok
  exact ok.2 a

omit h in
theorem restore (pc : Nat) (old : CancelState) (abi : NativeVolatile) :
    Keeps i a (restoreCheck i.s i.process pc old abi) := by
  apply expects_keeps
  intro u reply _ ok
  exact ok.2 a

omit h in
theorem allocateMask (old : CancelState) (abi : NativeVolatile) :
    Keeps i a (allocateMaskCheck i.s i.process old abi) := by
  apply expects_keeps
  intro u reply _ ok
  exact ok.2 a

end OutsideFixed

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
