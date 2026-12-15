import Proofs.Discv5ShellReceiveMacOSX86ClockPatch
import Proofs.Discv5ShellReceiveMacOSX86LinkedPeer
import Proofs.Discv5ShellReceiveMacOSChanges

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev changeBytes (changes : ByteEdits) := changes.applyTo patch

theorem LinkedRun.changes {base stop : Val} {s t : Cpu} {xs : List Access}
    {edits : ByteEdits} (h : LinkedRun base stop s xs t)
    (safe : ∀ w ∈ edits, ∀ o ∈ xs, Independent w.1 o) :
    LinkedRun base stop (changeBytes edits s) xs (changeBytes edits t) :=
  ByteEdits.both (P := fun u v => LinkedRun base stop u xs v) h
    (fun _ _ run w m => LinkedRun.commute run w.2 (safe w m))

namespace Clock
open Discv5.ShellNow.X86_64.MacOS

theorem change_many {s t : Cpu} {xs : Trace} {api : Val} {g : Grants}
    {c : ClockReply} {edits : ByteEdits} (e : Entry g api s)
    (h : Returned api (continuation s) c s xs t) (free : ∀ w ∈ edits, Elsewhere s w.1) :
    Returned api (continuation s) c (changeBytes edits s) xs (changeBytes edits t) := by
  induction edits generalizing s t with
  | nil => exact h
  | cons w ws ih =>
    have safe := free w (List.mem_cons_self ..)
    have entry := patch_entry e safe w.2
    have full : Returned api (continuation s) c (patch s w.1 w.2) xs (patch t w.1 w.2) :=
      ⟨prefix_patch e _ _ safe h.1,h.2⟩
    rw [← patch_return e safe w.2] at full ⊢
    exact ih entry full fun x m => free x (List.mem_cons_of_mem _ m)

end Clock

end Discv5.ShellReceive.MacOS.X86_64
