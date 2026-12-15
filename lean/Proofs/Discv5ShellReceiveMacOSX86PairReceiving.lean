import Proofs.Discv5ShellReceiveMacOSX86PairPending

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


def ReleaseSocket (s u : Cpu) (exports : String → Val) (p : ProcessView)
    (old : CancelState) (q : Queue) (abi : ReleaseABI) (tr : List Access) (v : Cpu) :=
  ∃ front tail w, tr = front ++ tail ∧ ReleaseRun s u exports p old q abi front w ∧
    w.mem.readSize .q (p.thread+8) = q.previousHandler.toBitVec ∧
    Segment s.rip (continuation s) w tail v

theorem release_socket (e : Entry s exports process api rights req) (t : CleanupTargets s)
    (h : At s exports u 598) (held : Held s process old q 0 u.mem) (abi : ReleaseABI)
    (ready : pairSocketReady u) (clear : u.regs.r13 = 0) :
    ∃ tr v, ReleaseSocket s u exports process old q abi tr v ∧ tr.length = 21 ∧
      At s exports v 741 ∧ v.regs.r13 = 0 := by
  obtain ⟨front,w,run,k,point,d,err,flags⟩ := release_run e.layout t h held abi
  have test : pairSocketReady w = true := by rw [pairSocketReady,flags];exact ready
  obtain ⟨tail,v,j,branch,site,_,regs⟩ := after_restore point e.layout.outside e.socket
  rw [test] at site
  exact ⟨_,v,⟨front,tail,w,rfl,run,d.head,branch⟩,by simp [k,j],site,by rw [regs,err,clear]⟩

theorem datagram_entry (e : Entry s exports process api rights req) (h : At s exports u 741) :
    DatagramEntry s u process exports req := by
  have fd : receiveFD u = req.socket.descriptor.toUInt32 := by
    rw [receiveFD,h.descriptor]; exact e.start.layout.socket
  exact ⟨(h.toContext.receive_loans e.start.setup.receive).1,h.site,h.live,h.event,fd,
    e.start.layout.size,e.start.layout.addressSize⟩

def PairReceiving (s : Cpu) (exports : String → Val) (p : ProcessView) (api : Val) (c : ClockReply)
    (old : CancelState) (abi : ExitABI) (r : QueueOutput) (q : Queue) (result : RegisterOutput reg)
    (out : PairOutput poll) (tr : Trace) (v : Cpu) :=
  ∃ front tail w, tr.timed = front ++ tail ∧
    ThroughPoll s exports p api c old abi.poll r q result out {tr with timed := front} w ∧
    ReleaseSocket s w exports p old q abi.release tail v

theorem pair_receiving (e : Entry s exports process api rights req) (t : Targets s)
    (back : CleanupTargets s) (mode : waitPlan s c = .timer due) (old : CancelState) (abi : ExitABI)
    (opened : r.opened q) (loc : Location s process q) (fresh : Fresh table q)
    (owner : Owns table req.socket) {reg : Registration c.value.toNat due}
    (result : RegisterOutput reg) (ok : reg.copyout = some (registrationReceipt 0))
    {nonzero : socket ≠ 0}
    (out : PairOutput (PairPollResult.socket (due := due) (origin := c.value.toNat) socket flags nonzero)) :
    ∃ tr v, PairReceiving s exports process api c old abi r q result out tr v ∧ tr.length ≤ 112 ∧
      ClockGranted s api rights tr.clock ∧ At s exports v 741 ∧ v.regs.r13 = 0 ∧
      Armed old table q due ∧ Owns (reserve table q) req.socket ∧ reg.timer.Due due ∧
      reg.timer.ActivationValid c.value.toNat ∧ Disarmed old table q due ∧ Owns table req.socket := by
  obtain ⟨start,w,run,n,grant,held,owns,kept,time,valid,route,err⟩ :=
    through_poll e t mode old abi.poll opened loc fresh owner result ok out
  obtain ⟨site,word⟩ := route
  have ready : pairSocketReady w = true := by
    rw [pairSocketReady,word,widened_zero,decide_eq_false nonzero];rfl
  obtain ⟨tail,v,body,k,point,clear⟩ := release_socket e back site held abi.release ready err
  refine ⟨{start with timed := start.timed ++ tail},v,⟨start.timed,tail,w,rfl,run,body⟩,?_,
    grant,point,clear,owns,kept,time,valid,⟨.exitPoll ..,released old fresh⟩,owner⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer

end Discv5.ShellReceive.MacOS.X86_64
