import Proofs.Discv5ShellReceiveMacOSArm64FrameRules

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

theorem errno (m : Memory) (val : BitVec 32) :
    (m.write32 i.process.errnoAddress val).cells a = m.cells a :=
  word_outside m val h.error

theorem stackPart (off width : Nat) (fit : off+width ≤ 272) :
    Apart a (savedBase i.s+BitVec.ofNat 64 off) width := by
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact h.stack _ (by omega)

theorem disable (old : CancelState) (abi : ABICompletion) :
    Keeps i a (disableCheck (context i.s i.exports i.process) old abi) := by
  apply expects_keeps
  intro u reply _ ok
  subst reply
  unfold setCancelReturn
  split
  · rfl
  exact word_outside _ _ (h.stackPart 224 4 (by decide))

omit h in
theorem lookup (pc : Nat) (abi : ABICompletion) :
    Keeps i a (lookupCheck (context i.s i.exports i.process) pc abi) := by
  apply expects_keeps
  intro u reply _ ok
  rw [ok.2]

omit h in
theorem thread (abi : ABICompletion) :
    Keeps i a (threadCheck (context i.s i.exports i.process) abi) := by
  apply expects_keeps
  intro u reply _ ok
  rw [ok.2]

theorem queue (r : QueueOutput) (abi : ABICompletion) :
    Keeps i a (queueCheck (context i.s i.exports i.process) r abi) := by
  apply expects_keeps
  intro u reply _ ok
  subst reply
  exact h.errno _ _

theorem close (fd : UInt32) (link : Address) (abi : ABICompletion) (r : Cleanup.CloseResult) :
    Keeps i a (closeCheck (context i.s i.exports i.process) fd link abi r) := by
  apply expects_keeps
  intro u reply _ ok
  subst reply
  exact h.errno _ _

theorem free (p : Address) (free : Cleanup.FreeABI) :
    Keeps i a (freeCheck (context i.s i.exports i.process) p free) := by
  apply expects_keeps
  intro u reply _ ok
  subst reply
  exact h.errno _ _

omit h in
theorem mask (pc : Nat) (old : CancelState) (abi : ABICompletion) :
    Keeps i a (maskCheck (context i.s i.exports i.process) pc old abi) := by
  apply expects_keeps
  intro u reply _ ok
  subst reply
  rfl

omit h in
theorem restore (old : CancelState) (abi : ABICompletion) :
    Keeps i a (restoreCheck (context i.s i.exports i.process) old abi) := by
  apply expects_keeps
  intro u reply _ ok
  subst reply
  rfl

omit h in
theorem enable (old : CancelState) (abi : ABICompletion) :
    Keeps i a (enableCheck (context i.s i.exports i.process) old abi) := by
  apply expects_keeps
  intro u reply _ ok
  subst reply
  rfl

omit h in
theorem selectEnable (old : CancelState) (abi : ABICompletion) :
    Keeps i a (selectEnableCheck (context i.s i.exports i.process) old abi) := by
  apply expects_keeps
  intro u reply _ ok
  subst reply
  rfl

end OutsideFixed

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.ARM64
