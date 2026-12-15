import Proofs.Discv5ShellReceiveMacOSArm64LoaderBytes
import Proofs.Discv5ShellReceiveMacOSReverseEdits

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (observe Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 4500000

open Discv5.ShellReceive.MacOS.X86_64 (ProcessView NativeReceive)
open Discv5.ShellReceive (ReceiveRequest)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)

open Discv5.ShellReceive.MacOS.X86_64 (PairPollResult)
open Now (savedBase)

open Discv5.Zero.ARM64 (Within)

namespace Binding

variable {slide stack : Address} {i : Image (BitVec 32)} {edits : ByteEdits}


/-- Remove the stale loader bytes replaced by the two full-width callback saves. -/
noncomputable def trim (stack : Address) (xs : ByteEdits) : ByteEdits := by
  classical
  exact xs.filter fun w => decide (Clear stack w.1)

theorem trim_mem {w} (h : w ∈ trim stack edits) : w ∈ edits ∧ Clear stack w.1 := by
  classical
  simpa only [trim,List.mem_filter,decide_eq_true_eq] using h

theorem trim_eq (stack : Address) (edits : ByteEdits) (m : Memory)
    {a : Address} (safe : Clear stack a) :
    (overlay (trim stack edits) m).cells a = (overlay edits m).cells a := by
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
      change (Memory.write8 _ w.1 w.2).cells w.1 = (Memory.write8 _ w.1 w.2).cells w.1
      simp only [Memory.write8,if_true,Memory.rawPerm,ih]
    split
    · change (Memory.write8 _ w.1 w.2).cells a = (Memory.write8 _ w.1 w.2).cells a
      simp only [Memory.write8,if_neg eq,ih]
    · change (overlay _ m).cells a = (Memory.write8 _ w.1 w.2).cells a
      simp only [Memory.write8,if_neg eq,ih]

theorem Supported.nested (h : Supported slide stack edits) (member : i ∈ armImages)
    (api : Address) (pending : Bool) (lazy : pending = true → i.eager = false) :
    Supported slide stack
      (trim stack edits ++ bindingWrites slide (stack-16) api i pending) := by
  intro w hw
  rcases List.mem_append.mp hw with first | rest
  · exact h w (trim_mem first).1
  exact (binding_writes_mem member api pending lazy w rest).elim Or.inl (fun a => .inr (.inr a))

end Binding

end Discv5.ShellReceive.MacOS.ARM64
