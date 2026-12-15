import Proofs.Discv5ShellReceiveMacOSX86PairStage
import Proofs.Discv5ShellReceiveMacOSX86FirstChecked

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

open Discv5.ShellReceive (ReceiveRequest)

variable {tr : Trace} {rights : Clock.Rights} {req : ReceiveRequest}

structure InitialLoader (s : Cpu) (exports : String → Val) (l : Loader) : Prop where
  loaded : LoadedAt s s exports l
  slots : ∀ w ∈ l.writes, Binding.SlotByte s.rip w.1
  safe : ∀ w ∈ l.writes, BeforeWait s w.1
  keep : ∀ i ∈ intelImages, Binding.Footprint s.rip i (l.flags i.pointerSlot) (BeforeWait s)

theorem Starts.guard_frame (h : Starts s api c tr (guardTrace s) t)
    (e : Entry s exports p api rights req) {a : Val} (d : BeforeWait s a) :
    t.mem.read a = s.mem.read a := by
  obtain ⟨x,now,run⟩ := h
  have pc : (prologue s).rip = pcAt s.rip LocalCall.now.slot := rfl
  obtain ⟨_,_,link,_⟩ := local_call .now s.rip (prologue s) pc e.start.entry.live e.start.entry.target
  change Discv5.ShellNow.X86_64.MacOS.continuation (clockChild s) = LocalCall.link s.rip .now at link
  rw [← link] at now
  have frame := (_root_.X86_64.MacOS.discv5_shell_now.equal.memorySafety _ _ _ _ _ _
    (Clock.clock_entry e.start.entry e.start.clock) now).2
  rw [run.frame (a := a) (fun o m => (d.guard o m).2.2),
    frame _ d.clock.2.2.1, (clock_link e.start.entry).1]
  exact (d.link.read _ _).trans (spills_frame d.saves 6 (by decide))

theorem Execution.loaded_guard (h : Execution s exports api c tr actions t)
    (e : Entry s exports p api rights req) (layout : ExportLayout s.rip exports)
    (last : ExternalPC s.rip t.rip) (init : InitialLoader s exports l) :
    ∃ u rest, tr.body = guardTrace s ++ rest ∧ Decision s exports c u ∧
      Replay s.rip (continuation s) exports u rest actions t ∧ LoadedAt s u exports l ∧
      Physical s exports api l.binder c l.writes tr (guardTrace s) [] (changeBytes l.writes u) := by
  obtain ⟨u,rest,eq,d,start,tail⟩ := h.guard e.start layout last
  have loaded : LoadedAt s u exports l :=
    ⟨init.loaded.table.frame init.keep (fun _ free => start.guard_frame e free),init.loaded.support⟩
  obtain ⟨child,post,front,now,body⟩ := Execution.edited e.start.entry e.start.clock h start
    l.writes init.safe (fun w m => (init.safe w m).guard)
  have same : child = changeBytes l.writes (clockChild s) := by
    have entry := h.choose_spec.1
    have safe : ∀ w ∈ l.writes, ∀ o ∈ tr.entry, Independent w.1 o := by
      intro w m
      have free := init.safe w m
      exact h.entry_apart e.start.entry free.code free.saves free.link
    exact (Retired.same_length (step := LinkedStep s.rip (continuation s)) linked_unique
      front (LinkedRun.changes entry.block safe) rfl).2
  subst child
  exact ⟨u,rest,eq,d,tail,loaded,front,post,now,.finish body⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
