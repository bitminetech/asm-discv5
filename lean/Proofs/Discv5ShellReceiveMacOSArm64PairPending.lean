import Proofs.Discv5ShellReceiveMacOSArm64Suspension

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


open Now (stackBase)
variable {table : DescriptorTable} {f : Fallback samples due q}
    {completion : SelectCompletion due samples.origin} {out : SelectOutput completion} {tr : Trace}


def AtPair (s : State) (api : Address) (exports : String → Address) (process : ProcessView)
    (samples : ClockSamples) (due : Nat) (old : CancelState) (abi : TimerABI)
    (r : QueueOutput) (q : Queue) (req : ReceiveRequest)
    (reg : Registration samples.origin due) (result : RegisterOutput reg) (tr : Trace) (z : State) :=
  let c := context s exports process
  ∃ front mid tail u t v w, tr.timed = front ++ mid ++ tail ∧
    RegistrationRun s api exports process samples due old abi.setup r reg result abi.install
      ⟨tr.start,front⟩ u t v ∧
    Segment c.base c.stop v mid w ∧
    Suspended c Service.pairPoll w (.common (.poll (c.sp+200) 2 0xffffffff)) tail z ∧
    PollArray c.sp (s.mem.read64 (s.readReg64 .x0)) (timerFD q) z.mem ∧
    z.mem.read32 (c.sp+200) = readFD req

theorem pair_prefix (e : TimerLoans s api exports process) (armed : samples.wait s = .timer due)
    (layout : HeadLayout s exports process q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (b : Buffers s process req) (apart : SocketApart s process)
    (fresh : Fresh table q) (owner : Owns table req.socket) (old : CancelState)
    (abi : TimerABI) (r : QueueOutput) (opened : r.opened q)
    (reg : Registration samples.origin due) (result : RegisterOutput reg)
    (ok : reg.copyout = some (registrationReceipt 0)) :
    ∃ tr z, AtPair s api exports process samples due old abi r q req reg result tr z ∧
      tr.length ≤ 134 ∧ CleanupReady (context s exports process) z.mem q 0 ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧ reg.timer.Due due ∧
      reg.timer.ActivationValid samples.origin ∧ (old = .enabled →
        Ownership old ⟨.armed q due,reserve table q,old,q.handler⟩
          ⟨.cancelled,table,.enabled,q.previousHandler⟩) := by
  obtain ⟨start,u,t,v,run,n,_,active,dest,_,write,k,resource,retained,_,_,mem⟩ :=
    to_registration e armed layout fresh owner old abi.setup r opened
      (canRead_slice _ _ 208 4 _ (by decide) frame)
      (canRead_slice _ _ 128 8 _ (by decide) frame) reg result abi.install
  let c := context s exports process
  have grant := run.release e layout opened frame mem
  have effect := run.effect (abi := abi) k mem
  have socket := effect.socket_word b apart
  obtain ⟨mid,j,init,point,_,words,_,_,args⟩ :=
    pair_setup e.area ⟨active,(installed_timer dest ok).1,write⟩ (effect.socket_read e)
  obtain ⟨tail,z,call,l⟩ := enter_service Service.pairPoll point.active point.pc _ args
  have changed : Changes (working c) v.mem z.mem := by
    rw [call.memory,words]; exact poll_work ..
  have fds : PollArray c.sp (s.mem.read64 (s.readReg64 .x0)) (timerFD q) z.mem := by
    rw [call.memory,words,← socket]
    have array := poll_array e.area (pollSocket v) v.mem
    rw [grant.fd] at array
    exact array
  have handle : HandlerRecord c z.mem := by
    obtain ⟨_,_,_,setup,_⟩ := run.setup
    apply (setup.record frame).work e.area
    refine Changes.trans ?_ changed
    rw [mem]
    exact (record_work c _ _).trans (register_work c _ reg)
  have handler := (grant.preserve e.area changed).handler handle layout.handler
    (changed.readable _ _ (effect.effect.readable _ _ layout.area.readable))
  obtain ⟨dueTime,valid⟩ := Registration.active_or_enqueued ok
  refine ⟨⟨start.start,start.timed ++ mid ++ tail⟩,z,
    ⟨start.timed,mid,tail,u,t,v,_,rfl,run,init,call,fds,
      fds.first.trans (congrArg UInt32.toBitVec b.fd)⟩,?_,
    handler.ready e.area active.slide grant.tls,⟨resource,.arm ..⟩,retained,dueTime,valid,
    fun enabled => Lifetime.cancel_armed due enabled fresh⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
