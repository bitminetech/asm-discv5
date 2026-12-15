import Proofs.Discv5ShellReceiveMacOSX86BindingRun

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

namespace Timer

variable {tr more : Trace}
variable {binder : Val} {edits : ByteEdits} {schedule used : List Binding.Event}

/-- Replay from the loaded image. The two entry traces precede the body,
whose actions include each actual dyld resolution in execution order. -/
def Physical (s : Cpu) (exports : String → Val) (api binder : Val) (c : ClockReply)
    (edits : ByteEdits) (tr : Trace) (xs : List Access) (schedule : List Binding.Event) (t : Cpu) :=
  let child := changeBytes edits (clockChild s)
  LinkedRun s.rip (continuation s) (changeBytes edits s) tr.entry child ∧
  ∃ post, Clock.Complete s api c child tr.clock post ∧
    Binding.Run s.rip (continuation s) binder exports post xs schedule t

theorem ThroughClock.physical (h : ThroughClock s api c tr xs (changeBytes edits s) t)
    (exec : Execution s exports api c tr actions v)
    (safe : ∀ w ∈ edits, UntilSlot s w.1)
    (e : EntryLoans s exports)
    (tail : Binding.Run s.rip (continuation s) binder exports t ys schedule u) :
    Physical s exports api binder c edits tr (xs ++ ys) schedule u := by
  obtain ⟨child,post,front,now,body⟩ := h
  have first := exec.choose_spec.1
  have entry : ∀ w ∈ edits, ∀ o ∈ tr.entry, Independent w.1 o := by
    intro w m
    have d := safe w m
    exact exec.entry_apart e d.code d.saves d.link
  obtain ⟨_,rfl⟩ := Retired.same_length (step := LinkedStep s.rip (continuation s)) linked_unique front (LinkedRun.changes first.block entry) rfl
  exact ⟨front,_,now,Series.prepend body tail⟩

theorem Physical.append (h : Physical s exports api binder c edits tr xs schedule t)
    (tail : Binding.Run s.rip (continuation s) binder exports t ys used u) :
    Physical s exports api binder c edits tr (xs ++ ys) (schedule ++ used) u := by
  obtain ⟨front,_,now,body⟩ := h
  exact ⟨front,_,now,body.append tail⟩

theorem Physical.reply (h : Physical s exports api binder c edits tr xs schedule t)
    {a : Action} (call : Perform s.rip exports t a [] u) :
    Physical s exports api binder c edits tr xs (schedule ++ [.inl a]) u := by
  obtain ⟨front,_,now,body⟩ := h
  exact ⟨front,_,now,Binding.Run.reply body call⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
