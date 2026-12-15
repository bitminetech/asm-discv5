import Proofs.Discv5ShellReceiveMacOSArm64RegistrationError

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

open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
open Discv5.ENREndpoint.ARM64 (canRead_slice)
open Now (savedBase ReturnedFrame)

structure TimerABI where
  setup : SetupABI
  install : ABICompletion
  lookup : ABICompletion
  release : ReleaseABI

variable {api : Address} {exports : String → Address} {process : ProcessView}
    {samples : ClockSamples} {due : Nat} {old : CancelState} {abi : TimerABI}
    {r : QueueOutput} {q : Queue} {errno : UInt32}

def RegisterFailure (s : State) (api : Address) (exports : String → Address)
    (process : ProcessView) (samples : ClockSamples) (due : Nat) (old : CancelState)
    (q : Queue) (abi : TimerABI) (r : QueueOutput) (reg : Registration samples.origin due)
    (result : RegisterOutput reg) (tr : Trace) (out : State) : Prop :=
  ∃ front tail u v w, tr.timed = front ++ tail ∧
    RegistrationRun s api exports process samples due old abi.setup r reg result abi.install
      ⟨tr.start,front⟩ u v w ∧
    FailureRun (context s exports process) w old q abi.lookup abi.release tail out

def Abort (old : CancelState) (table : DescriptorTable) (q : Queue) :=
  Ownership old ⟨.callable q,reserve table q,old,q.handler⟩
    ⟨.disabledForClose q,reserve table q,.disabled,q.handler⟩

theorem registration_failure (e : TimerLoans s api exports process)
    (armed : samples.wait s = .timer due) (req : ReceiveRequest) (table : DescriptorTable)
    (layout : HeadLayout s exports process q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (fresh : Fresh table q) (owner : Owns table req.socket) (old : CancelState)
    (abi : TimerABI) (r : QueueOutput) (opened : r.opened q)
    (reg : Registration samples.origin due) (result : RegisterOutput reg)
    (failed : Failure reg errno) :
    ∃ trace out, RegisterFailure s api exports process samples due old q abi r reg result trace out ∧
      trace.length ≤ 167 ∧ ReturnedFrame s out ∧ EventImage out.mem (s.readReg64 .x2) (nativeIdle errno) ∧
      Completion req (samples.wait s) samples.origin (nativeIdle errno) ∧
      nativeIdle errno ≠ .idle 0 ∧ OwnsQueue old table q ∧ Owns (reserve table q) req.socket ∧
      Abort old table q ∧ Detached old table q ∧ Owns table req.socket := by
  obtain ⟨start,v,w,x,run,n,saved,active,dest,zero,_,_,resource,retained,_,_,mem⟩ :=
    to_registration e armed layout fresh owner old abi.setup r opened
      (canRead_slice _ _ 208 4 _ (by decide) frame)
      (canRead_slice _ _ 128 8 _ (by decide) frame) reg result abi.install
  have grant := run.release e layout opened frame mem
  obtain ⟨tail,out,path,k,restored,_,event⟩ :=
    error_exit e.area active grant e.wait.event zero reg failed dest abi.lookup abi.release
  refine ⟨⟨start.start,start.timed ++ tail⟩,out,⟨start.timed,tail,v,w,x,rfl,run,path⟩,?_,
    Now.restored_entry saved restored,event,.registrationError due armed errno failed.valid,
    native_idle_nonzero _ failed.valid,resource,retained,
    Ownership.abortRegistration _ _ errno failed.valid,detached old fresh,owner⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
