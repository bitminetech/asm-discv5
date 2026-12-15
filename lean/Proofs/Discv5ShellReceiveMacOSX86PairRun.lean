import Proofs.Discv5ShellReceiveMacOSX86PairRoute
import Proofs.Discv5ShellReceiveMacOSSelectLifetime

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


theorem installed_timer (dest : RegistrationRoute s exports process u reg)
    (ok : reg.copyout = some (registrationReceipt 0)) :
    At s exports u 334 ∧ u.regs.r13 = 0 := by
  have time := (Registration.active_or_enqueued ok).1
  cases reg with
  | queued | active => exact dest
  | receiptError | systemError => cases time

structure Armed (old : CancelState) (table : DescriptorTable) (q : Queue) (due : Nat) : Prop where
  acquire : OwnsQueue old table q
  arm : Ownership old ⟨.callable q,reserve table q,old,q.handler⟩
    ⟨.armed q due,reserve table q,old,q.handler⟩

def PairRun (s u : Cpu) (exports : String → Val) (p : ProcessView) (q : Queue)
    (abi : NativeVolatile) (out : PairOutput poll) (tr : List Access) (v : Cpu) :=
  ∃ pre call tail x y, tr = pre ++ call ++ tail ∧ PairSetup s u q pre x ∧
    Invocation s exports Site.pair x (pairArgs s) abi (pairReply s p x.mem out) call y ∧
    Segment s.rip (continuation s) y tail v ∧ v.mem = pairMemory s p (pushed s 383 x.mem) poll

theorem pair_run (a : Layout s process) (t : Targets s) (h : At s exports u 334)
    (held : Held s process old q 0 u.mem) (zero : u.regs.r14 = 0) (clean : u.regs.r13 = 0)
    (abi : NativeVolatile) (out : PairOutput poll) :
    ∃ tr v, PairRun s u exports process q abi out tr v ∧ tr.length ≤ 16 ∧
      Held s process old q 0 v.mem ∧ PairRoute s exports process v poll ∧ v.regs.r13 = 0 ∧
      v.mem = pairMemory s process (pushed s 383 (pairRecord s u.mem)) poll := by
  obtain ⟨pre,x,body,n,point,keep,mem,e,f,args⟩ := pair_setup a h held
  obtain ⟨delta,kept⟩ := pair_post a keep poll
  obtain ⟨call,y,run,k,post⟩ :=
    invoke point a Site.pair _ args abi (pairReply s process x.mem out) delta
  have empty := post.ready.trans (f.trans zero)
  have write : y.mem = pairMemory s process (pushed s 383 x.mem) poll := post.memory
  obtain ⟨tail,v,l,branch,same,err,route⟩ := pair_route a t post.active empty out post.value write
  refine ⟨_,v,⟨pre,call,tail,x,y,rfl,body,run,branch,same.trans write⟩,?_,?_,route,?_,?_⟩
  · simp only [List.length_append];omega
  · rw [same,write]; exact kept
  · rw [err,post.error,e,clean]
  · rw [same,write,mem]

structure PollABI where
  timer : TimerABI
  wait : NativeVolatile

def ThroughPoll (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val) (c : ClockReply)
    (old : CancelState) (abi : PollABI) (r : QueueOutput) (q : Queue) (result : RegisterOutput reg)
    (out : PairOutput poll) (tr : Trace) (v : Cpu) :=
  ∃ front tail x w, tr.timed = front ++ tail ∧
    RegistrationRun s exports p api c old abi.timer r q result {tr with timed := front} x w ∧
    PairRun s w exports p q abi.wait out tail v

theorem through_poll (e : Entry s exports process api rights req) (t : Targets s)
    (mode : waitPlan s c = .timer due) (old : CancelState) (abi : PollABI) (opened : r.opened q)
    (loc : Location s process q) {table : DescriptorTable} (fresh : Fresh table q)
    (owner : Owns table req.socket) {reg : Registration c.value.toNat due}
    (result : RegisterOutput reg) (ok : reg.copyout = some (registrationReceipt 0))
    {poll : PairPollResult due c.value.toNat} (out : PairOutput poll) :
    ∃ tr v, ThroughPoll s exports process api c old abi r q result out tr v ∧ tr.length ≤ 91 ∧
      ClockGranted s api rights tr.clock ∧ Held s process old q 0 v.mem ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧ reg.timer.Due due ∧
      reg.timer.ActivationValid c.value.toNat ∧ PairRoute s exports process v poll ∧ v.regs.r13 = 0 := by
  obtain ⟨start,x,w,run,n,grant,_,held,owns,kept,zero,dest,_⟩ :=
    registration e t mode old abi.timer opened loc fresh owner result
  obtain ⟨site,clean⟩ := installed_timer dest ok
  obtain ⟨tail,v,body,k,keep,route,err,_⟩ := pair_run e.layout t site held zero clean abi.wait out
  obtain ⟨time,valid⟩ := Registration.active_or_enqueued ok
  refine ⟨{start with timed := start.timed ++ tail},v,⟨start.timed,tail,x,w,rfl,run,body⟩,?_,
    grant,keep,⟨owns,.arm ..⟩,kept,time,valid,route,err⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.X86_64
