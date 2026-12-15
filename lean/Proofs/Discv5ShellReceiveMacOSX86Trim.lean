import Proofs.Discv5ShellReceiveMacOSX86LoaderBytes
import Proofs.Discv5ShellReceiveMacOSReverseEdits

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSend.X86_64.Linux (patch_outside patchMemory)

namespace Binding

variable {stack : Val} {i : Image UInt8} {edits : ByteEdits}


/-- Remove the stale loader bytes replaced by the two full-width callback saves. -/
noncomputable def trim (stack : Val) (xs : ByteEdits) : ByteEdits := by
  classical
  exact xs.filter fun w => decide (Clear stack w.1)

theorem trim_mem {w} (h : w ∈ trim stack edits) : w ∈ edits ∧ Clear stack w.1 := by
  classical
  simpa only [trim,List.mem_filter,decide_eq_true_eq] using h

theorem trim_eq (stack : Val) (edits : ByteEdits) (m : Mem)
    {a : Val} (safe : Clear stack a) :
    (overlay (trim stack edits) m).read a = (overlay edits m).read a := by
  classical
  induction edits using ByteEdits.from_end with
  | nil => rfl
  | append_singleton xs w ih =>
    have append : trim stack (xs ++ [w]) =
        trim stack xs ++ (if Clear stack w.1 then [w] else []) := by
      by_cases keep : Clear stack w.1 <;> simp [trim,List.filter_append,keep]
    rw [append,overlay_append,overlay_append]
    by_cases eq : a = w.1
    · subst a
      rw [if_pos safe]
      change (patchMemory _ _ _).read w.1 = (patchMemory _ _ _).read w.1
      rw [patch_here,patch_here]
    split
    · change (patchMemory _ w.1 w.2).read a = (patchMemory _ w.1 w.2).read a
      rw [patch_outside _ _ _ _ eq,patch_outside _ _ _ _ eq,ih]
    · change (overlay _ m).read a = (patchMemory _ w.1 w.2).read a
      rw [patch_outside _ _ _ _ eq,ih]

theorem Supported.nested (h : Supported base stack edits) (member : i ∈ intelImages)
    (api : Val) (pending : Bool) (lazy : pending = true → i.eager = false) :
    Supported base stack
      (trim stack edits ++ bindingWrites base (stack-16) api i pending) := by
  intro w hw
  rcases List.mem_append.mp hw with first | rest
  · exact h w (trim_mem first).1
  exact (binding_writes_mem member api pending lazy w rest).elim Or.inl (fun a => .inr (.inr a))

end Binding

end Discv5.ShellReceive.MacOS.X86_64
