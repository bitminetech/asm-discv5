import Proofs.Discv5ShellReceiveMacOSArm64NoQueue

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

open Discv5.ShellReceive (ReceiveRequest DescriptorTable)
open Discv5.ShellReceive.MacOSQueue (Ownership)
open Now (savedBase ReturnedFrame)

def context (s : State) (exports : String → Address) (process : ProcessView) : Context :=
  ⟨s.pc,s.readReg64 .lr,exports,process,savedBase s,s.readReg64 .x2⟩

structure TimerLoans (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) : Prop where
  wait : WaitLoans s api exports process
  old : savedBase s + 224 ≠ 0
  mode : s.mem.canRead (savedBase s + 224) 4 = true
  tls : ∀ i < 272, Apart (savedBase s + BitVec.ofNat 64 i) process.errnoAddress 4

variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat}

theorem TimerLoans.area (e : TimerLoans s api exports process) :
    Area (context s exports process) :=
  ⟨e.old,e.wait.space,e.wait.err,e.tls⟩

structure Entry (s u : State) (exports : String → Address) (process : ProcessView)
    (samples : ClockSamples) (due : Nat) : Prop where
  atWait : AtWait s u samples
  active : Active (context s exports process) u
  site : u.pc = sitePC s.pc 41
  tick : (u.readReg64 (.gpr 24)).toNat = due
  read : u.mem.canRead (savedBase s + 224) 4 = true

theorem timer_start (e : TimerLoans s api exports process) (armed : samples.wait s = .timer due) :
    ∃ tr u, StartRun s api exports samples tr u ∧ tr.length ≤ 66 ∧ Entry s u exports process samples due := by
  obtain ⟨front,v,run,n,target,live,space,saved,ctx,dest,event,writes⟩ := start_run e.wait samples
  rw [armed] at target
  have header : AtWait s v samples := ⟨saved,ctx,dest,event,writes⟩
  have stack : v.sp = savedBase s := saved.1
  refine ⟨front,v,run,n,header,⟨?_,live,stack,event,space.record.aligned,e.wait.slide⟩,
    target.1,target.2,(wait_changes process header).readable _ _ e.mode⟩
  have value := space.input
  rw [stack,event] at value
  exact value

structure Trace where
  start : StartTrace
  timed : List Observation

def Trace.length (tr : Trace) := tr.start.length + tr.timed.length

def AllocationFailure (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) (samples : ClockSamples) (old : CancelState) (abi : FailureABI)
    (r : QueueOutput) (tr : Trace) (out : State) : Prop :=
  ∃ u, StartRun s api exports samples tr.start u ∧
    NoQueueRun (context s exports process) u old abi r tr.timed out

def NoResource (old : CancelState) (table : DescriptorTable) (head : UInt64) : Prop :=
  Ownership old ⟨.start,table,old,head⟩ ⟨.disabledForAcquire,table,.disabled,head⟩ ∧
  Ownership old ⟨.disabledForAcquire,table,.disabled,head⟩ ⟨.returned,table,old,head⟩

theorem allocation_failure (e : TimerLoans s api exports process)
    (armed : samples.wait s = .timer due) (old : CancelState) (abi : FailureABI)
    (r : QueueOutput) (failed : r.failed) (req : ReceiveRequest)
    (table : DescriptorTable) (head : UInt64) :
    ∃ tr out, AllocationFailure s api exports process samples old abi r tr out ∧
      tr.length ≤ 105 ∧ ReturnedFrame s out ∧
      EventImage out.mem (s.readReg64 .x2) (nativeIdle r.errno) ∧
      Completion req (samples.wait s) samples.origin (nativeIdle r.errno) ∧
      nativeIdle r.errno ≠ .idle 0 ∧ NoResource old table head := by
  obtain ⟨front,v,start,k,entry⟩ := timer_start e armed
  obtain ⟨tail,out,path,n,restored,_,event⟩ :=
    no_queue e.area entry.active entry.site entry.read e.wait.event old abi r failed
  refine ⟨⟨front,tail⟩,out,⟨v,start,path⟩,?_,Now.restored_entry entry.atWait.saved restored,
    event,.allocationError due armed r.errno failed.2,native_idle_nonzero _ failed.2,
    .disable table head,.allocationFailure table head r.errno failed.2⟩
  dsimp only [Trace.length]
  omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
