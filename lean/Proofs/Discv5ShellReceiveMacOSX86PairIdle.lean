import Proofs.Discv5ShellReceiveMacOSX86PairRun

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

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


open Discv5.ShellReceive (Event)
variable {event : Event}


inductive IdleResult : PairPollResult due origin → Event → Prop where
  | error (e : UInt32) (ok : validError .macos e) : IdleResult (.error e ok) (nativeIdle e)
  | elapsed (tick : Nat) (ordered : origin ≤ tick)
      (activated : due ≤ tick % MacOSAbsoluteClock.modulus) :
    IdleResult (.elapsed tick ordered activated) (.idle 0)

theorem pair_idle (e : Entry s exports process api rights req) (t : CleanupTargets s)
    (held : Held s process old q 0 u.mem) (clear : u.regs.r13 = 0)
    (result : IdleResult poll event) (dest : PairRoute s exports process u poll)
    (lookupABI : NativeVolatile) (abi : ReleaseABI) :
    ∃ tr v, IdleExit s u exports process old q lookupABI abi tr v ∧ tr.length ≤ 37 ∧
      Restored s v ∧ EventImage s v event := by
  cases result with
  | error err valid =>
    obtain ⟨site,empty,read⟩ := dest
    exact lookup_idle e t held empty site read lookupABI abi
  | elapsed =>
    obtain ⟨site,empty⟩ := dest
    obtain ⟨tr,v,last,n,back,image⟩ := release_idle e t site held abi empty 0 clear
    exact ⟨tr,v,.direct last,by omega,back,image⟩

structure Disarmed (old : CancelState) (table : DescriptorTable) (q : Queue) (due : Nat) : Prop where
  exit : Ownership old ⟨.armed q due,reserve table q,old,q.handler⟩
    ⟨.disabledForClose q,reserve table q,.disabled,q.handler⟩
  closed : Released old table q

structure ExitABI where
  poll : PollABI
  lookup : NativeVolatile
  release : ReleaseABI

def IdleRun (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val) (c : ClockReply)
    (old : CancelState) (abi : ExitABI) (r : QueueOutput) (q : Queue) (result : RegisterOutput reg)
    (out : PairOutput poll) (tr : Trace) (v : Cpu) :=
  ∃ front tail w, tr.timed = front ++ tail ∧
    ThroughPoll s exports p api c old abi.poll r q result out {tr with timed := front} w ∧
    IdleExit s w exports p old q abi.lookup abi.release tail v

theorem timer_idle (e : Entry s exports process api rights req) (t : Targets s)
    (back : CleanupTargets s) (mode : waitPlan s c = .timer due) (old : CancelState) (abi : ExitABI)
    (opened : r.opened q) (loc : Location s process q) {table : DescriptorTable} (fresh : Fresh table q)
    (owner : Owns table req.socket) {reg : Registration c.value.toNat due}
    (result : RegisterOutput reg) (ok : reg.copyout = some (registrationReceipt 0))
    {poll : PairPollResult due c.value.toNat} (out : PairOutput poll) (finish : IdleResult poll event) :
    ∃ tr v, IdleRun s exports process api c old abi r q result out tr v ∧ tr.length ≤ 128 ∧
      ClockGranted s api rights tr.clock ∧ Restored s v ∧ EventImage s v event ∧
      Completion req (waitPlan s c) c.value.toNat event ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧ reg.timer.Due due ∧
      reg.timer.ActivationValid c.value.toNat ∧ Disarmed old table q due ∧ Owns table req.socket := by
  obtain ⟨start,w,run,n,grant,held,owns,kept,time,valid,route,err⟩ :=
    through_poll e t mode old abi.poll opened loc fresh owner result ok out
  obtain ⟨tail,v,body,k,restored,image⟩ := pair_idle e back held err finish route abi.lookup abi.release
  refine ⟨{start with timed := start.timed ++ tail},v,⟨start.timed,tail,w,rfl,run,body⟩,?_,
    grant,restored,image,?_,owns,kept,time,valid,⟨.exitPoll ..,released old fresh⟩,owner⟩
  · simp only [Trace.length,List.length_append] at *;omega
  · cases finish with
    | error code good => exact .pollError code good
    | elapsed tick ordered activated => exact .timerElapsed due tick mode ordered activated

end Timer

end Discv5.ShellReceive.MacOS.X86_64
