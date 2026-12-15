import Proofs.Discv5ShellReceiveMacOSX86ReturnChecks

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Timer

variable {pc : Nat} {op : Service} {site : Site pc op} {arg : NativeRequest}
    {abi : NativeVolatile} {r : Return} {l : Loader} {p : ProcessView}

open Discv5.ShellReceive.MacOSQueue (Queue CancelState)


open Discv5.ShellReceive (Event)

namespace Exchange

variable {i : Input} {c : ClockReply} {due : Nat}

variable {a : Val} {watch : Val → Prop} {trace : Trace}

theorem OutsideFixed.no_loader (h : OutsideFixed i a) :
    ¬ Binding.LoaderByte i.s.rip (sp i.s-8) a := by
  have first := h.ordinary intelImages[0] (List.getElem_mem (by decide : 0 < intelImages.length))
  have inner := h.nested intelImages[0] (List.getElem_mem (by decide : 0 < intelImages.length))
  rintro (⟨j,m,_,k,hk,eq⟩|(⟨k,hk,eq⟩|⟨k,hk,eq⟩)|(⟨k,hk,eq⟩|⟨k,hk,eq⟩))
  · exact (h.ordinary j m).slot k hk eq
  · exact first.index k hk eq
  · exact first.cookie k hk eq
  · exact inner.index k hk eq
  exact inner.cookie k hk eq

theorem OutsideFixed.initial (h : OutsideFixed i a) (g : Loans i) (load : LoadGrants watch i l)
    (pre : Physical i.s i.exports i.api l.binder c l.writes trace (guardTrace i.s) [] t)
    (safe : ∀ o ∈ trace.entry, Independent a o) :
    readAt a t = readAt a i.s := by
  obtain ⟨front,v,now,run⟩ := pre
  have e := g.entry.start.entry
  have pc : (prologue i.s).rip = pcAt i.s.rip LocalCall.now.slot := rfl
  obtain ⟨_,_,link,_⟩ := local_call .now i.s.rip (prologue i.s) pc e.live e.target
  change Discv5.ShellNow.X86_64.MacOS.continuation (clockChild i.s) = LocalCall.link i.s.rip .now at link
  obtain ⟨entry,pos,here⟩ := Clock.edited_entry (Clock.clock_entry e g.entry.start.clock)
    (edits := l.writes) (fun w m => (load.initial.safe w m).clock) h.start.clock
  unfold Clock.Complete at now
  rw [← link,← pos] at now
  have frame := (_root_.X86_64.MacOS.discv5_shell_now.equal.memorySafety _ _ _ _ _ _ entry now).2
  have body := h.start.guard
  generalize guardTrace i.s = ys at run body
  cases run with
  | finish trail =>
    refine (LinkedRun.frame trail (a := a) (fun o m => (body o m).2.2)).trans ?_
    refine (frame a here.2.2.1).trans ?_
    exact (LinkedRun.frame front (a := a) (fun o m => (safe o m).2.2)).trans
      (load.initial.loaded.support.outside _ h.no_loader)

end Exchange

end Timer

end Discv5.ShellReceive.MacOS.X86_64
