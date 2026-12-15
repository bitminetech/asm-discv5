import Proofs.Discv5ShellReceiveMacOSX86PhysicalPeer

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

namespace Clock
open Discv5.ShellNow.X86_64.MacOS

variable {a : Val} {edits : ByteEdits} {g : Grants} {rights : Rights} {path : Trace}

theorem edited_entry (e : Entry g api s) (safe : ∀ w ∈ edits, Elsewhere s w.1)
    (away : Elsewhere s a) :
    let u := changeBytes edits s
    Entry g api u ∧ Discv5.ShellNow.X86_64.MacOS.continuation u =
      Discv5.ShellNow.X86_64.MacOS.continuation s ∧ Elsewhere u a := by
  induction edits generalizing s with
  | nil => exact ⟨e,rfl,away⟩
  | cons w ws ih =>
    have grant := safe w (List.mem_cons_self ..)
    have base := patch_entry e grant w.2
    obtain ⟨entry,link,here⟩ :=
      ih base (fun v m => safe v (List.mem_cons_of_mem _ m)) away
    exact ⟨entry,link.trans (patch_return e grant w.2),here⟩

theorem edited_shift (e : EntryLoans s exports) (map : Mapping s api rights)
    (safe : ∀ w ∈ edits, Elsewhere (clockChild s) w.1)
    (away : Elsewhere (clockChild s) a)
    (h : Portion s api c (changeBytes edits (clockChild s)) path t) (b : BitVec 8) :
    Portion s api c (patch (changeBytes edits (clockChild s)) a b) path (patch t a b) := by
  obtain ⟨entry,pos,here⟩ := edited_entry (clock_entry e map) safe away
  have pc : (prologue s).rip = pcAt s.rip LocalCall.now.slot := rfl
  obtain ⟨_,_,link,_⟩ := local_call .now s.rip (prologue s) pc e.live e.target
  change Discv5.ShellNow.X86_64.MacOS.continuation (clockChild s) = LocalCall.link s.rip .now at link
  unfold Portion at h ⊢
  rw [← pos.trans link] at h ⊢
  exact prefix_patch entry a b here h

theorem edited_full (e : EntryLoans s exports) (map : Mapping s api rights)
    (safe : ∀ w ∈ edits, Elsewhere (clockChild s) w.1)
    (away : Elsewhere (clockChild s) a)
    (h : Complete s api c (changeBytes edits (clockChild s)) path t) (b : BitVec 8) :
    Complete s api c (patch (changeBytes edits (clockChild s)) a b) path (patch t a b) :=
  ⟨edited_shift e map safe away h.1 b,h.2⟩

end Clock

end Discv5.ShellReceive.MacOS.X86_64
