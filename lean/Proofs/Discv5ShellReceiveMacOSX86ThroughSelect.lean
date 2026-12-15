import Proofs.Discv5ShellReceiveMacOSX86SelectRoute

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

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}

variable {p x y : Val} {size : Nat}

variable {fd : Val} {bytes : Nat → BitVec 8}

variable {result : SelectCompletion due origin} {fdReady timerReady : Bool}


structure SelectABI where
  enable : NativeVolatile
  wait : NativeVolatile

def SelectRun (s u : Cpu) (exports : String → Val) (process : ProcessView) (old : CancelState)
    (q : Queue) (p x : Val) (choice : SetABI) (abi : SelectABI) (out : SelectOutput result)
    (tr : List Access) (v : Cpu) :=
  ∃ front call tail w z, tr = front ++ call ++ tail ∧
    ToSelect s u exports process old q p x choice abi.enable front w ∧
    ReadySet s process old q p x (pushed s 547 w.mem) ∧
    Invocation s exports Site.selectWait w (waitSet p x q.fd.toBitVec) abi.wait
      (waitReply s process w.mem p x q.fd.toBitVec out) call z ∧
    Segment s.rip (continuation s) z tail v

theorem select_run (a : Layout s process) (t : SetTargets s) (targets : Targets s)
    (h : At s exports u 429) (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (space : SetSpace s process p x q.fd.toBitVec)
    (zero : u.regs.r14 = 0) (choice : SetABI) (abi : SelectABI) (out : SelectOutput result) :
    ∃ tr v, SelectRun s u exports process old q p x choice abi out tr v ∧ tr.length ≤ 38 ∧
      Held s process old q p v.mem ∧ v.regs.r13 = u.regs.r13 ∧ SelectRoute s exports process v result := by
  obtain ⟨pre,w,run,k,point,ready,e,f,args⟩ := to_select a t h held fd b space choice abi.enable
  obtain ⟨safe,keep⟩ := selected_frame (exports := exports) a space ready result
  obtain ⟨call,z,body,n,post⟩ := protected_call point a Site.selectWait _ args abi.wait
    (waitReply s process w.mem p x q.fd.toBitVec out) safe
  have mem : z.mem = selectedMem process (pushed s 547 w.mem) p x q.fd.toBitVec result := post.memory
  have after : AfterSet s process old q p x z.mem := by rw [mem];exact keep
  obtain ⟨tail,v,l,path,same,err,route⟩ :=
    select_route a targets post.active after b space (post.ready.trans (f.trans zero)) out post.value mem
  refine ⟨_,v,⟨pre,call,tail,w,z,rfl,run,ready.push a space 547,body,path⟩,?_,
    by rw [same];exact after.queue,err.trans (post.error.trans e),route⟩
  simp only [List.length_append];omega

def ThroughSelect (s : Cpu) (exports : String → Val) (process : ProcessView) (api : Val)
    (r : Fallback c due q) (p : Val) (abi : SelectABI) (out : SelectOutput result) (tr : Trace) (v : Cpu) :=
  ∃ front tail w, tr.timed = front ++ tail ∧ RetryRun s exports process api r {tr with timed := front} w ∧
    SelectRun s w exports process r.old q p (socketWord s) r.choice abi out tail v

theorem through_select (e : RetryLoans s exports process api rights req table q)
    (mode : waitPlan s c = .timer due) (r : Fallback c due q)
    (space : SetSpace s process p (socketWord s) q.fd.toBitVec)
    (abi : SelectABI) {result : SelectCompletion due c.value.toNat} (out : SelectOutput result) :
    ∃ tr v, ThroughSelect s exports process api r p abi out tr v ∧ tr.length ≤ 129 ∧
      ClockGranted s api rights tr.clock ∧ Held s process r.old q p v.mem ∧
      v.regs.r13 = 0 ∧ SelectRoute s exports process v result ∧ Armed r.old table q due ∧
      r.reg.timer.Due due ∧ r.reg.timer.ActivationValid c.value.toNat := by
  obtain ⟨front,w,sz,run,n,grant,point,held,fd,b,err,zero,owns,time,valid⟩ := retry e mode r
  obtain ⟨tail,v,body,k,keep,code,route⟩ :=
    select_run e.entry.layout e.set e.targets point held fd b space zero r.choice abi out
  refine ⟨{front with timed := front.timed ++ tail},v,⟨front.timed,tail,w,rfl,run,body⟩,?_,
    grant,keep,code.trans err,route,owns,time,valid⟩
  simp only [Trace.length,List.length_append] at *
  omega

def AtSelect (s : Cpu) (exports : String → Val) (process : ProcessView) (api : Val)
    (r : Fallback c due q) (p : Val) (enable : NativeVolatile) (tr : Trace) (v : Cpu) :=
  ∃ front mid tail w z, tr.timed = front ++ mid ++ tail ∧
    RetryRun s exports process api r {tr with timed := front} w ∧
    ToSelect s w exports process r.old q p (socketWord s) r.choice enable mid z ∧
    Call s exports Site.selectWait z (waitSet p (socketWord s) q.fd.toBitVec) tail v

theorem select_prefix (e : RetryLoans s exports process api rights req table q)
    (mode : waitPlan s c = .timer due) (r : Fallback c due q)
    (space : SetSpace s process p (socketWord s) q.fd.toBitVec) (enable : NativeVolatile) :
    ∃ tr v, AtSelect s exports process api r p enable tr v ∧ tr.length ≤ 122 ∧
      ClockGranted s api rights tr.clock ∧ ReadySet s process r.old q p (socketWord s) v.mem ∧
      Armed r.old table q due ∧ r.reg.timer.Due due ∧ r.reg.timer.ActivationValid c.value.toNat := by
  obtain ⟨front,w,sz,run,n,grant,point,held,fd,b,_,_,owns,time,valid⟩ := retry e mode r
  obtain ⟨mid,z,body,k,site,ready,_,_,args⟩ :=
    to_select e.entry.layout e.set point held fd b space r.choice enable
  have call := enter site e.entry.layout Site.selectWait _ args
  have steps : (path Site.selectWait z).length = 2 := rfl
  refine ⟨{front with timed := front.timed ++ mid ++ path Site.selectWait z},_,
    ⟨front.timed,mid,_,w,z,rfl,run,body,call⟩,?_,grant,?_,owns,time,valid⟩
  · simp only [Trace.length,List.length_append] at *;omega
  · rw [call.memory]; exact ready.push e.entry.layout space 547

end Timer

end Discv5.ShellReceive.MacOS.X86_64
