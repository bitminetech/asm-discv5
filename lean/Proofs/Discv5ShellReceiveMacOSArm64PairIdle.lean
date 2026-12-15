import Proofs.Discv5ShellReceiveMacOSArm64PairEntry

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

open Discv5.ShellReceive (validError Event)

inductive IdleResult : PairPollResult due origin → Event → Prop where
  | error (e : UInt32) (ok : validError .macos e) : IdleResult (.error e ok) (nativeIdle e)
  | elapsed (tick : Nat) (ordered : origin ≤ tick)
      (activated : due ≤ tick % MacOSAbsoluteClock.modulus) :
    IdleResult (.elapsed tick ordered activated) (.idle 0)

theorem idle_result {p : PairPollResult due samples.origin} {event : Event}
    (armed : samples.wait s = .timer due) (req : ReceiveRequest) (h : IdleResult p event) :
    Completion req (samples.wait s) samples.origin event := by
  cases h with
  | error e ok => exact .pollError e ok
  | elapsed tick ordered activated => exact .timerElapsed due tick armed ordered activated

inductive PairIdle (c : Context) (s : State) (old : CancelState) (q : Queue)
    (get : ABICompletion) (abi : ReleaseABI) : List Observation → State → Prop where
  | failed {front tail : List Observation} {v out : State}
      (read : LookupRun c Service.timerErrno s get front v)
      (last : ReleaseIdle c v old q abi tail out) :
      PairIdle c s old q get abi (front ++ tail) out
  | expired {tr : List Observation} {out : State}
      (last : ReleaseIdle c s old q abi tr out) : PairIdle c s old q get abi tr out

theorem pair_idle (a : Area c) (h : Active c s) (space : ReleaseSpace c s.mem old q)
    (safe : ∀ j < 64, Apart (c.sp + BitVec.ofNat 64 j) c.event 24)
    (clear : s.readReg64 (.gpr 23) = 0)
    {p : PairPollResult due origin} {event : Event} (result : IdleResult p event)
    (route : PairRoute c s p) (get : ABICompletion) (abi : ReleaseABI) :
    ∃ tr out, PairIdle c s old q get abi tr out ∧ tr.length ≤ 45 ∧ Reloaded s out ∧
      EventImage out.mem c.event event := by
  cases result with
  | error err valid =>
    have val : err.toBitVec.zeroExtend 64 = (UInt64.ofNat err.toNat).toBitVec := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth]
    obtain ⟨front,v,call,k,act,site,f,flags,code⟩ := lookup Service.timerErrno loads_timed h route.1 get
    rw [route.2.2,val] at code
    obtain ⟨tail,out,run,n,restored,_,event⟩ :=
      release_idle a act site (by rw [f.memory];exact space) abi safe (flags.trans route.2.1) _ code
    exact ⟨_,out,.failed call run,by simp [n,k],f.saved.reload restored,event⟩
  | elapsed =>
    obtain ⟨tr,out,run,n,restored,_,event⟩ := release_idle a h route.1 space abi safe route.2 0 clear
    exact ⟨tr,out,.expired run,by omega,restored,event⟩

structure Disarmed (old : CancelState) (table : DescriptorTable) (q : Queue) (due : Nat) : Prop where
  exit : Ownership old ⟨.armed q due,reserve table q,old,q.handler⟩
    ⟨.disabledForClose q,reserve table q,.disabled,q.handler⟩
  closed : Detached old table q

def IdleRun (s : State) (api : Address) (exports : String → Address) (process : ProcessView)
    (samples : ClockSamples) (due : Nat) (old : CancelState) (q : Queue) (abi : TimerABI)
    (r : QueueOutput) (reg : Registration samples.origin due) (result : RegisterOutput reg)
    (wait : ABICompletion) (p : PairPollResult due samples.origin) (reply : PairOutput p)
    (tr : Trace) (out : State) :=
  ∃ front tail z, tr.timed = front ++ tail ∧
    ThroughPoll s api exports process samples due old abi r reg result wait p reply ⟨tr.start,front⟩ z ∧
    PairIdle (context s exports process) z old q abi.lookup abi.release tail out

theorem timer_idle (e : TimerLoans s api exports process)
    (armed : samples.wait s = .timer due) (table : DescriptorTable)
    (layout : HeadLayout s exports process q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (b : Buffers s process req) (apart : SocketApart s process)
    (fresh : Fresh table q) (owner : Owns table req.socket) (old : CancelState)
    (abi : TimerABI) (r : QueueOutput) (opened : r.opened q)
    (reg : Registration samples.origin due) (result : RegisterOutput reg)
    (receipt : reg.copyout = some (registrationReceipt 0)) (wait : ABICompletion)
    (p : PairPollResult due samples.origin) (reply : PairOutput p) (event : Event)
    (finish : IdleResult p event) :
    ∃ trace out, IdleRun s api exports process samples due old q abi r reg result wait p reply trace out ∧
      trace.length ≤ 185 ∧ ReturnedFrame s out ∧ EventImage out.mem (s.readReg64 .x2) event ∧
      Completion req (samples.wait s) samples.origin event ∧
      (event = .idle 0 → Expiry samples.params.scale (deadline s).toNat samples.before samples.origin) ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧ Disarmed old table q due ∧
      Owns table req.socket := by
  obtain ⟨start,z,run,n,saved,active,grant,_,route,clear,resource,retained,_⟩ :=
    through_poll e armed table layout frame b apart fresh owner old abi r opened reg result receipt wait p reply
  obtain ⟨tail,out,path,k,restored,image⟩ :=
    pair_idle e.area active grant e.wait.event clear finish route abi.lookup abi.release
  have done := idle_result armed req finish
  refine ⟨⟨start.start,start.timed ++ tail⟩,out,⟨start.timed,tail,z,rfl,run,path⟩,?_,
    Now.restored_entry saved restored,image,done,?_,resource,retained,
    ⟨.exitPoll ..,detached old fresh⟩,owner⟩
  · simp only [Trace.length,List.length_append] at *
    omega
  · intro empty
    subst event
    exact zero_idle_has_clock_evidence samples.ordered done

end Timer

end Discv5.ShellReceive.MacOS.ARM64
