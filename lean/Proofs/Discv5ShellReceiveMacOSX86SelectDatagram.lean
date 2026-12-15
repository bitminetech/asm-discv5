import Proofs.Discv5ShellReceiveMacOSX86SelectIdle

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

variable {owners : Val → Option Nat}


def HeapSocket (s u : Cpu) (exports : String → Val) (p : ProcessView)
    (old : CancelState) (q : Queue) (bitmap : Val) (free : Cleanup.FreeABI)
    (abi : ReleaseABI) (tr : List Access) (v : Cpu) :=
  ∃ front tail w, tr = front ++ tail ∧ HeapRelease s u exports p old q bitmap free abi front w ∧
    w.mem.readSize .q (p.thread+8) = q.previousHandler.toBitVec ∧
    Segment s.rip (continuation s) w tail v

theorem heap_socket (e : RetryLoans s exports process api rights req table q)
    (a : Allocation s process q owners) (h : At s exports u 598)
    (held : Held s process old q a.ptr u.mem) (abi : ReleaseABI)
    (ready : u.regs.r14 = 1) (clear : u.regs.r13 = 0) :
    ∃ tr v, HeapSocket s u exports process old q a.ptr a.free abi tr v ∧ tr.length = 26 ∧
      At s exports v 741 ∧ v.regs.r13 = 0 := by
  obtain ⟨front,w,run,k,point,d,err,flags⟩ :=
    heap_release e.entry.layout e.set.toCleanupTargets a.scratch a.space.nonnull a.free h held abi
  have test : pairSocketReady w = true := by rw [pairSocketReady,flags,ready];rfl
  obtain ⟨tail,v,j,branch,site,_,regs⟩ := after_restore point e.entry.layout.outside e.entry.socket
  rw [test] at site
  exact ⟨_,v,⟨front,tail,w,rfl,run,d.head,branch⟩,by simp [k,j],site,by rw [regs,err,clear]⟩

def SelectedReceiving (s : Cpu) (exports : String → Val) (process : ProcessView) (api : Val)
    (r : Fallback c due q) (a : Allocation s process q owners) (out : SelectOutput result)
    (tr : Trace) (v : Cpu) :=
  ∃ front tail w, tr.timed = front ++ tail ∧
    ThroughSelect s exports process api r a.ptr a.abi out {tr with timed := front} w ∧
    HeapSocket s w exports process r.old q a.ptr a.free r.abi.release tail v

theorem selected_receiving (e : RetryLoans s exports process api rights req table q)
    (mode : waitPlan s c = .timer due) (r : Fallback c due q) (a : Allocation s process q owners)
    (out : SelectOutput (SelectCompletion.socket (due := due) (origin := c.value.toNat) timerReady)) :
    ∃ tr v, SelectedReceiving s exports process api r a out tr v ∧ tr.length ≤ 155 ∧
      ClockGranted s api rights tr.clock ∧ At s exports v 741 ∧ v.regs.r13 = 0 ∧
      Armed r.old table q due ∧ r.reg.timer.Due due ∧ r.reg.timer.ActivationValid c.value.toNat ∧
      a.Restored r.old table req := by
  obtain ⟨front,w,run,n,grant,held,err,route,owns,time,valid⟩ := through_select e mode r a.space a.abi out
  obtain ⟨site,ready⟩ := route
  obtain ⟨tail,v,body,k,point,clear⟩ := heap_socket e a site held r.abi.release ready err
  refine ⟨{front with timed := front.timed ++ tail},v,⟨front.timed,tail,w,rfl,run,body⟩,?_,
    grant,point,clear,owns,time,valid,a.lifetime r.old e⟩
  simp only [Trace.length,List.length_append] at *
  omega

def SelectedDatagram (s : Cpu) (exports : String → Val) (process : ProcessView) (api : Val)
    (r : Fallback c due q) (a : Allocation s process q owners) (out : SelectOutput result)
    (receive : NativeVolatile) (reply : NativeReceive req) (tr : Trace) (v : Cpu) :=
  ∃ front tail w, tr.timed = front ++ tail ∧
    SelectedReceiving s exports process api r a out {tr with timed := front} w ∧
    DatagramReplay s w exports process receive r.abi.lookup reply tail v

theorem selected_datagram (e : RetryLoans s exports process api rights req table q)
    (mode : waitPlan s c = .timer due) (r : Fallback c due q) (a : Allocation s process q owners)
    (out : SelectOutput (SelectCompletion.socket (due := due) (origin := c.value.toNat) timerReady))
    (layout : Sender.Layout s g) (receive : NativeVolatile) (reply : NativeReceive req)
    (copy : NativeCopy reply) :
    ∃ tr v, SelectedDatagram s exports process api r a out receive reply tr v ∧
      tr.length ≤ 228 ∧ ClockGranted s api rights tr.clock ∧ Restored s v ∧
      EventImage s v (received .macos req reply.reply) ∧
      Completion req (waitPlan s c) c.value.toNat (received .macos req reply.reply) ∧
      Armed r.old table q due ∧ r.reg.timer.Due due ∧ r.reg.timer.ActivationValid c.value.toNat ∧
      a.Restored r.old table req := by
  obtain ⟨start,w,run,n,grant,site,_,owns,time,valid,last⟩ := selected_receiving e mode r a out
  obtain ⟨tail,v,body,k,restored,image⟩ := receive_datagram e.entry site layout receive r.abi.lookup reply copy
  refine ⟨{start with timed := start.timed ++ tail},v,⟨start.timed,tail,w,rfl,run,body⟩,?_,
    grant,restored,image,.selectedSocket due mode _ reply.accepted,owns,time,valid,last⟩
  simp only [Trace.length,List.length_append] at *
  omega

def SelectedSuspended (s : Cpu) (exports : String → Val) (process : ProcessView) (api : Val)
    (r : Fallback c due q) (a : Allocation s process q owners) (out : SelectOutput result)
    (req : ReceiveRequest) (tr : Trace) (v : Cpu) :=
  ∃ front tail w, tr.timed = front ++ tail ∧
    SelectedReceiving s exports process api r a out {tr with timed := front} w ∧
    ReceivePrefix s w exports req tail v

theorem selected_suspended (e : RetryLoans s exports process api rights req table q)
    (mode : waitPlan s c = .timer due) (r : Fallback c due q) (a : Allocation s process q owners)
    (out : SelectOutput (SelectCompletion.socket (due := due) (origin := c.value.toNat) timerReady)) :
    ∃ tr v, SelectedSuspended s exports process api r a out req tr v ∧
      tr.length ≤ 164 ∧ ClockGranted s api rights tr.clock ∧ v.ms = none ∧
      Armed r.old table q due ∧ r.reg.timer.Due due ∧ r.reg.timer.ActivationValid c.value.toNat ∧
      a.Restored r.old table req := by
  obtain ⟨start,w,run,n,grant,site,_,owns,time,valid,last⟩ := selected_receiving e mode r a out
  obtain ⟨tail,v,body,k,live⟩ := receive_prefix (datagram_entry e.entry site)
  refine ⟨{start with timed := start.timed ++ tail},v,⟨start.timed,tail,w,rfl,run,body⟩,?_,
    grant,live,owns,time,valid,last⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.X86_64
