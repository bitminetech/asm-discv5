import Proofs.Discv5ShellReceiveMacOSX86NoQueue

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}


structure Trace where
  entry : List Access
  clock : Clock.Trace
  dispatch : List Access
  timed : List Access

def Trace.length (t : Trace) :=
  t.entry.length + t.clock.length + t.dispatch.length + t.timed.length

structure Entry (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val)
    (rights : Clock.Rights) (req : ReceiveRequest) : Prop where
  start : SingleEntry s exports p api rights req
  layout : Layout s p
  failed : canonical (s.rip+664) = true
  back : canonical (s.rip+640) = true
  socket : canonical (s.rip+741) = true

def StartRun (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val)
    (c : ClockReply) (old : CancelState) (abi : AcquireABI) (r : QueueOutput) (tr : Trace)
    (u v : Cpu) :=
  ∃ t, Segment s.rip (continuation s) s tr.entry (clockChild s) ∧
    Clock.Returned api (LocalCall.link s.rip .now) c (clockChild s) tr.clock t ∧
    Segment s.rip (continuation s) t tr.dispatch u ∧ AcquireRun s u exports p old abi r tr.timed v

def ClockGranted (s : Cpu) (api : Val) (rights : Clock.Rights) (trace : Clock.Trace) :=
  ∀ obs ∈ trace, Discv5.ShellNow.X86_64.MacOS.Granted rights api (clockChild s) obs

theorem timer_start (e : Entry s exports process api rights req) (mode : waitPlan s c = .timer due)
    (old : CancelState) (abi : AcquireABI) (r : QueueOutput) :
    ∃ tr u v, StartRun s exports process api c old abi r tr u v ∧ tr.length ≤ 35 ∧
      ClockGranted s api rights tr.clock ∧ Decision s exports c u ∧
      At s exports v r.dest ∧ v.regs.r15.toNat = due ∧ v.regs.rax = r.value ∧
      v.mem = queueMemory s u process old r ∧ SavedMode s old v.mem := by
  obtain ⟨front,clock,dispatch,t,u,run,now,grants,wait,k,d⟩ :=
    entry_decision e.start.entry api rights c (Clock.clock_entry e.start.entry e.start.clock)
      e.start.infinite e.start.immediate
  obtain ⟨tail,v,path,n,point,tick,value,mem⟩ := acquire e.layout d mode e.failed old abi r
  exact ⟨⟨front,clock,dispatch,tail⟩,u,v,⟨t,run,now,wait,path⟩,by simp only [Trace.length]; omega,
    grants,d,point,tick,value,mem,by rw [mem]; exact acquired_mode e.layout u old r⟩

def AllocationFailure (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val)
    (c : ClockReply) (old : CancelState) (abi : FailureABI) (r : QueueOutput) (tr : Trace) (t : Cpu) :=
  ∃ front tail u v, tr.timed = front ++ tail ∧
    StartRun s exports p api c old abi.acquire r {tr with timed := front} u v ∧
    FailedQueue s v exports p old abi tail t

theorem allocation_failure (e : Entry s exports process api rights req) (mode : waitPlan s c = .timer due)
    (old : CancelState) (abi : FailureABI) (r : QueueOutput) (failed : r.failed)
    (table : DescriptorTable) (head : UInt64) :
    ∃ tr t, AllocationFailure s exports process api c old abi r tr t ∧ tr.length ≤ 59 ∧
      ClockGranted s api rights tr.clock ∧ Restored s t ∧ EventImage s t (nativeIdle r.errno) ∧
      Completion req (waitPlan s c) c.value.toNat (nativeIdle r.errno) ∧
      nativeIdle r.errno ≠ .idle 0 ∧
      Ownership old ⟨.start,table,old,head⟩ ⟨.disabledForAcquire,table,.disabled,head⟩ ∧
      Ownership old ⟨.disabledForAcquire,table,.disabled,head⟩ ⟨.returned,table,old,head⟩ := by
  obtain ⟨start,u,v,path,n,granted,_,point,_,_,mem,saved⟩ := timer_start e mode old abi.acquire r
  rw [QueueOutput.error failed] at point
  have read : v.mem.readSize .d process.errnoAddress = r.errno.toBitVec.zeroExtend 64 := by
    rw [mem];exact read_errno _ _ _
  obtain ⟨tail,t,finish,k,restored,image⟩ :=
    failed_queue (r := r) e.layout e.start.setup.receive point saved read e.back e.socket abi
  refine ⟨{start with timed := start.timed ++ tail},t,⟨start.timed,tail,u,v,rfl,path,finish⟩,?_,
    granted,restored,image,.allocationError due mode r.errno failed.2,native_idle_nonzero _ failed.2,
    .disable ..,.allocationFailure table head r.errno failed.2⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.X86_64
