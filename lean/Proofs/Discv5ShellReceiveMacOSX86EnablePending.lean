import Proofs.Discv5ShellReceiveMacOSX86Callback
import Proofs.Discv5ShellReceiveMacOSX86SuspendedExchange

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError Event received)
open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState Ownership Fresh reserve)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer.Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

open Discv5.Bucket.X86_64 (continuation)
open Discv5.Action.X86_64 (Access)

def Enabling (i : Input) {pc : Nat} (site : RestoreAt pc) (u : Cpu)
    (tr : List Access) (v : Cpu) : Prop :=
  ∃ front tail w, tr = front ++ tail ∧ Segment i.s.rip (continuation i.s) u front w ∧
    Call i.s i.exports site.site w (.cancelState (cancelWord i.old) 0) tail v

theorem enable (g : Loans i) {pc : Nat} (r : RestoreAt pc) {u : Cpu} {q : OpenQueue i} {p : Val}
    (point : At i.s i.exports u pc) (held : Held i.s i.process i.old q.q p u.mem) :
    ∃ tr v, Enabling i r u tr v ∧ tr.length = 4 ∧ v.ms = none ∧
      CleanupReady i.s i.exports i.process v.mem i.old q.q p := by
  have a := g.entry.layout
  obtain ⟨front,w,k,body,site,mem,_,_,_,args⟩ := restore_setup point a r held.saved
  have call := enter site a r.site _ args
  have n : (path r.site w).length = 2 := rfl
  refine ⟨_,_,⟨front,_,w,rfl,body,call⟩,by simp [k,n],call.live,?_⟩
  rw [call.memory,mem]
  exact (held.keep ((QueueFrame.refl _ _ _).push a (pc+9))).ready a g.set.toCleanupTargets q.loc

def BeforeTimer (q : OpenQueue i) (c : ClockReply) (abi : SetupABI) (tr : Trace) (v : Cpu) :=
  ∃ front tail w, tr.timed = front ++ tail ∧
    InstalledRun i.s i.exports i.process i.api c i.old abi q.opened {tr with timed := front} w ∧
    Enabling i afterInstall w tail v

theorem before_timer (g : Loans i) (mode : waitPlan i.s c = .timer due)
    (q : OpenQueue i) (abi : SetupABI) :
    ∃ tr v, BeforeTimer q c abi tr v ∧ tr.length ≤ 52 ∧
      ClockGranted i.s i.api i.rights tr.clock ∧ v.ms = none ∧
      CleanupReady i.s i.exports i.process v.mem i.old q.q 0 ∧ NoBitmap i q.q ∧
      OwnsQueue i.old i.table q.q ∧ (i.old = .enabled →
        Ownership i.old ⟨.callable q.q,reserve i.table q.q,i.old,q.q.handler⟩
          ⟨.cancelled,i.table,.enabled,q.q.previousHandler⟩) := by
  obtain ⟨start,w,run,n,grant,point,_,held⟩ := installed_run g.entry mode i.old abi q.valid q.loc
  obtain ⟨tail,v,body,k,live,ready⟩ := enable g afterInstall (q := q) point held
  refine ⟨{start with timed := start.timed ++ tail},v,⟨start.timed,tail,w,rfl,run,body⟩,?_,
    grant,live,ready,Lifetime.no_buffer i.old i.owners q.fresh g.socket,owns_queue _ q.fresh,
    fun enabled => Lifetime.cancel_before_arm enabled q.fresh⟩
  simp only [Trace.length,List.length_append] at *
  omega

def BeforeSelect (r : Retry i c due) (a : Allocation i.s i.process r.q i.owners)
    (tr : Trace) (v : Cpu) :=
  ∃ front mid tail u w, tr.timed = front ++ mid ++ tail ∧
    RetryRun i.s i.exports i.process i.api r.fallback {tr with timed := front} u ∧
    SetRun i.s u i.exports i.process i.old r.q a.ptr (socketWord i.s) r.choice mid w ∧
    Enabling i afterBitmap w tail v

theorem before_select (g : Loans i) (mode : waitPlan i.s c = .timer due)
    (r : Retry i c due) (a : Allocation i.s i.process r.q i.owners) :
    ∃ tr v, BeforeSelect r a tr v ∧ tr.length ≤ 115 ∧
      ClockGranted i.s i.api i.rights tr.clock ∧ v.ms = none ∧
      CleanupReady i.s i.exports i.process v.mem i.old r.q a.ptr ∧ a.ptr ≠ 0 ∧
      ActiveQueue r.toReceipt a.ptr v ∧ a.Restored i.old i.table i.req := by
  obtain ⟨start,u,sz,run,n,grant,point,held,fd,b,_,_,armed,d,valid⟩ :=
    retry (r.loans g) mode r.fallback
  obtain ⟨mid,w,setup,k,site,data,_,_,_⟩ :=
    set_run g.entry.layout g.set point held fd b a.space r.choice
  obtain ⟨tail,v,body,j,live,ready⟩ := enable g afterBitmap (q := r.toOpenQueue) site data.queue
  have kept := MacOSQueue.reserve_preserves_socket _ _ _ r.fresh g.socket
  refine ⟨{start with timed := start.timed ++ mid ++ tail},v,⟨start.timed,mid,tail,u,w,rfl,run,
    setup,body⟩,?_,grant,live,ready,a.space.nonnull,⟨⟨armed,d,valid⟩,
    ⟨kept,ready.1,by simp [reserve]⟩,fun enabled => Lifetime.cancel_armed due enabled r.fresh⟩,
    a.lifetime i.old (r.loans g)⟩
  simp only [Trace.length,List.length_append] at *
  omega

end Timer.Exchange

end Discv5.ShellReceive.MacOS.X86_64
