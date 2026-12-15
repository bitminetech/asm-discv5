import Proofs.Discv5ShellReceiveMacOSArm64HeapRelease

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellNow.ARM64.System (Loaded sitePC)
open Discv5.ShellSockaddr.ARM64 (Within observe Observation)
open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

open Discv5.ShellReceive.MacOSQueue (CancelState)

namespace Timer

variable {c : Context} {s t u : State}

open Discv5.ShellReceive.MacOSQueue (Queue)
open Discv5.Bucket.ARM64 (read64_write64 read64_write64_disjoint write64_outside)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult readyDescriptorCount)
variable {origin due : Nat}

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)
variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {req : ReceiveRequest}

variable {p : Address} {x y : BitVec 32} {m n : Memory}

open Cleanup (FreeClose FreeABI Scratch CloseResult closeWrites)

open Discv5.ShellReceive (validError Event)

def ReleasedIdle (c : Context) (s : State) (old : CancelState) (q : Queue) (p : Address)
    (free : FreeABI) (abi : ReleaseABI) (tr : List Observation) (out : State) :=
  ∃ front v tail, tr = front ++ tail ∧ HeapRelease c s old q p free abi front v ∧
    Segment c.base c.stop v tail out

theorem heap_idle (a : Area c) (h : Active c s) (pc : s.pc = sitePC c.base 147)
    (space : HeapSpace c s.mem old q p) (free : FreeABI) (abi : ReleaseABI)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (zero : s.readReg32 (.gpr 22) = 0)
    (code : UInt64) (err : s.readReg64 (.gpr 23) = code.toBitVec) :
    ∃ tr out, ReleasedIdle c s old q p free abi tr out ∧ tr.length = 46 ∧
      Reloaded s out ∧ EventImage out.mem c.event (.idle code) := by
  obtain ⟨front,v,path,n,act,site,saved,_,count,error,_⟩ := heap_release a h pc space free abi
  have low : v.readReg .W32 (.gpr 22) = 0 := by
    change ((v.readReg64 (.gpr 22)).truncate 32).zeroExtend 64 = _
    rw [count,show (s.readReg64 (.gpr 22)).truncate 32 = 0 from zero];rfl
  obtain ⟨tail,out,k,run,rest,_,event⟩ := idle_exit act site low safe code (error.trans err)
  exact ⟨_,out,⟨front,v,tail,rfl,path,run⟩,by simp [n,k],saved.reload rest,event⟩

inductive SelectIdle : SelectCompletion due origin → Event → Prop where
  | error (err : UInt32) (positive : validError .macos err) :
    SelectIdle (.error err positive) (nativeIdle err)
  | queue (tick : Nat) (ordered : origin ≤ tick)
      (activated : due ≤ tick % MacOSAbsoluteClock.modulus) :
    SelectIdle (.queue tick ordered activated) (.idle 0)

theorem SelectIdle.completion {r : SelectCompletion due samples.origin} {event : Event}
    (result : SelectIdle r event) (armed : samples.wait s = .timer due) (req : ReceiveRequest) :
    Completion req (samples.wait s) samples.origin event := by
  cases result with
  | error err valid => exact .selectError due armed err valid
  | queue tick order activation => exact .timerElapsed due tick armed order activation

inductive IdleAfterSelect (c : Context) (s : State) (old : CancelState) (q : Queue) (p : Address)
    (get : ABICompletion) (free : FreeABI) (abi : ReleaseABI) : List Observation → State → Prop where
  | error {front tail : List Observation} {v out : State}
      (read : LookupRun c Service.timerErrno s get front v)
      (last : ReleasedIdle c v old q p free abi tail out) :
      IdleAfterSelect c s old q p get free abi (front ++ tail) out
  | expired {tr : List Observation} {out : State}
      (last : ReleasedIdle c s old q p free abi tr out) :
      IdleAfterSelect c s old q p get free abi tr out

theorem idle_selected (a : Area c) (h : Active c s) (space : HeapSpace c s.mem old q p)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (clear : s.readReg64 (.gpr 23) = 0) {r : SelectCompletion due origin} {event : Event}
    (finish : SelectIdle r event) (route : SelectRoute c s r)
    (get : ABICompletion) (free : FreeABI) (abi : ReleaseABI) :
    ∃ tr out, IdleAfterSelect c s old q p get free abi tr out ∧ tr.length ≤ 52 ∧ Reloaded s out ∧
      EventImage out.mem c.event event := by
  cases finish with
  | error err valid =>
    have val : err.toBitVec.zeroExtend 64 = (UInt64.ofNat err.toNat).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    obtain ⟨front,v,call,k,act,site,f,flags,code⟩ := lookup Service.timerErrno loads_timed h route.1 get
    rw [route.2.2,val] at code
    have zero : v.readReg32 (.gpr 22) = 0 := (congrArg (BitVec.truncate 32) flags).trans route.2.1
    obtain ⟨tail,out,run,n,restored,event⟩ :=
      heap_idle a act site (by rw [f.memory];exact space) free abi safe zero _ code
    exact ⟨_,out,.error call run,by simp [n,k],f.saved.reload restored,event⟩
  | queue =>
    obtain ⟨tr,out,run,n,restored,event⟩ := heap_idle a h route.1 space free abi safe route.2 0 clear
    exact ⟨tr,out,.expired run,by omega,restored,event⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
