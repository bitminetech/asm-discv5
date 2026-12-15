import Proofs.Discv5ShellReceiveMacOSArm64PairFrame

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

variable {reg : Registration samples.origin due} {result : RegisterOutput reg}
    {tr : Trace} {v : State}

theorem installed_timer (dest : RegistrationRoute c v reg)
    (receipt : reg.copyout = some (registrationReceipt 0)) :
    v.pc = sitePC c.base 82 ∧ v.readReg64 (.gpr 23) = 0 := by
  have armed := (Registration.active_or_enqueued receipt).1
  cases reg with
  | queued | active => exact dest
  | systemError | receiptError => cases armed

theorem RegistrationRun.effect
    (run : RegistrationRun s api exports process samples due old abi.setup r reg result abi.install tr u t v)
    (k : Kept u v)
    (mem : v.mem = registerMemory (context s exports process)
      (timerRecord t.mem (savedBase s) (t.readReg64 (.gpr 24))) reg) :
    TimerMemory s v process := by
  obtain ⟨_,_,_,setup,_⟩ := run.setup
  refine ⟨?_,k.socket.trans setup.entry.atWait.context⟩
  rw [mem]
  have f := (record_work (context s exports process) t.mem (t.readReg64 (.gpr 24))).trans
    (register_work _ _ reg)
  exact setup.effects.trans (weaken f (fun a h => local_during a (working_local h)))

structure Armed (old : CancelState) (table : DescriptorTable) (q : Queue) (due : Nat) : Prop where
  acquire : OwnsQueue old table q
  arm : Ownership old ⟨.callable q,reserve table q,old,q.handler⟩
    ⟨.armed q due,reserve table q,old,q.handler⟩

structure ThroughPoll (s : State) (api : Address) (exports : String → Address) (process : ProcessView)
    (samples : ClockSamples) (due : Nat) (old : CancelState) (abi : TimerABI) (r : QueueOutput)
    (reg : Registration samples.origin due) (result : RegisterOutput reg) (wait : ABICompletion)
    (response : PairPollResult due samples.origin) (out : PairOutput response)
    (trace : Trace) (z : State) : Prop where
  run : ∃ front tail u t v, trace.timed = front ++ tail ∧
    RegistrationRun s api exports process samples due old abi.setup r reg result abi.install
      ⟨trace.start,front⟩ u t v ∧
    PairRun (context s exports process) v response out wait tail z ∧
    pollSocket v = s.mem.read64 (s.readReg64 .x0) ∧
    v.mem.read32 (savedBase s+208) = (r.value.truncate 32) ∧
    Changes (working (context s exports process)) t.mem z.mem

theorem through_poll (e : TimerLoans s api exports process)
    (armed : samples.wait s = .timer due) (table : DescriptorTable)
    (layout : HeadLayout s exports process q) (frame : s.mem.canRead (savedBase s) 272 = true)
    (b : Buffers s process req) (apart : SocketApart s process)
    (fresh : Fresh table q) (owner : Owns table req.socket) (old : CancelState)
    (abi : TimerABI) (r : QueueOutput) (opened : r.opened q)
    (reg : Registration samples.origin due) (result : RegisterOutput reg)
    (receipt : reg.copyout = some (registrationReceipt 0)) (wait : ABICompletion)
    (response : PairPollResult due samples.origin) (out : PairOutput response) :
    ∃ trace z, ThroughPoll s api exports process samples due old abi r reg result wait response out trace z ∧
      trace.length ≤ 140 ∧ SavedFrame (Now.childState s) z ∧ Active (context s exports process) z ∧
      ReleaseSpace (context s exports process) z.mem old q ∧ TimerMemory s z process ∧
      PairRoute (context s exports process) z response ∧ z.readReg64 (.gpr 23) = 0 ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧
      reg.timer.Due due ∧ reg.timer.ActivationValid samples.origin := by
  obtain ⟨start,u,t,v,run,n,saved,active,dest,zero,write,k,resource,retained,_,_,mem⟩ :=
    to_registration e armed layout fresh owner old abi.setup r opened
      (canRead_slice _ _ 208 4 _ (by decide) frame)
      (canRead_slice _ _ 128 8 _ (by decide) frame) reg result abi.install
  have grant := run.release e layout opened frame mem
  have effect := run.effect (abi := abi) k mem
  have socket := effect.socket_word b apart
  obtain ⟨pc,clean⟩ := installed_timer dest receipt
  obtain ⟨tail,z,path,m,live,spills,keep,route,err,delta⟩ :=
    pair_run e.area ⟨active,pc,write⟩ (effect.socket_read e) (effect.effect.readable _ _ frame)
      zero clean response out wait
  have descriptor : v.mem.read32 (savedBase s+208) = r.value.truncate 32 := by
    refine grant.fd.trans ?_
    rw [← opened.1]
    simp [pollWord,BitVec.zeroExtend,BitVec.truncate,BitVec.setWidth_setWidth_of_le]
  have after : Changes (working (context s exports process)) t.mem z.mem := by
    refine Changes.trans ?_ delta
    rw [mem]
    exact (record_work (context s exports process) _ _).trans (register_work _ _ reg)
  refine ⟨⟨start.start,start.timed ++ tail⟩,z,⟨⟨start.timed,tail,u,t,v,rfl,run,path,socket,descriptor,after⟩⟩,?_,
    saved_trans saved spills,live,grant.preserve e.area delta,effect.use keep delta,route,err,
    ⟨resource,.arm ..⟩,retained,Registration.active_or_enqueued receipt⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.ARM64
