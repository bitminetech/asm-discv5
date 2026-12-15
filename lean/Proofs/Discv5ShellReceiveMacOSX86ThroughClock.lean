import Proofs.Discv5ShellReceiveMacOSX86LocalPrefix
import Proofs.Discv5ShellReceiveMacOSX86Changes

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000


namespace Timer

variable {s v : Cpu} {api a : Val} {exports : String → Val}
    {tr : Trace} {actions : List Action} {rights : Clock.Rights} {c : ClockReply}


def ThroughClock (s : Cpu) (api : Val) (c : ClockReply)
    (tr : Trace) (xs : List Access) (initial t : Cpu) :=
  ∃ child post, LinkedRun s.rip (continuation s) initial tr.entry child ∧
    Clock.Complete s api c child tr.clock post ∧
    LinkedRun s.rip (continuation s) post xs t

theorem Execution.edited (e : EntryLoans s exports) (map : Clock.Mapping s api rights)
    (h : Execution s exports api c tr actions v) {xs : List Access} {u : Cpu}
    (start : Starts s api c tr xs u) (edits : ByteEdits)
    (pre : ∀ w ∈ edits, BeforeWait s w.1)
    (safe : ∀ w ∈ edits, ∀ o ∈ xs, Independent w.1 o) :
    ThroughClock s api c tr xs (changeBytes edits s) (changeBytes edits u) := by
  obtain ⟨x,now,run⟩ := start
  have entry : ∀ w ∈ edits, ∀ o ∈ tr.entry, Independent w.1 o := by
    intro w m
    have d := pre w m
    exact h.entry_apart e d.code d.saves d.link
  have front := h.choose_spec.1
  refine ⟨changeBytes edits (clockChild s),changeBytes edits x,
    LinkedRun.changes front.block entry,?_,LinkedRun.changes run safe⟩
  have pc : (prologue s).rip = pcAt s.rip LocalCall.now.slot := rfl
  obtain ⟨_,_,link,_⟩ := local_call .now s.rip (prologue s) pc e.live e.target
  change Discv5.ShellNow.X86_64.MacOS.continuation (clockChild s) = LocalCall.link s.rip .now at link
  unfold Clock.Complete
  rw [← link] at now ⊢
  exact Clock.change_many (Clock.clock_entry e map) now (fun w m => (pre w m).clock)

end Timer

end Discv5.ShellReceive.MacOS.X86_64
