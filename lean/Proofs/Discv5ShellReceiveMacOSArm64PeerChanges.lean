import Proofs.Discv5ShellReceiveMacOSArm64ClockPatch
import Proofs.Discv5ShellReceiveMacOSArm64LinkedPeer
import Proofs.Discv5ShellReceiveMacOSChanges

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

abbrev changeBytes (changes : ByteEdits) := changes.applyTo patch

theorem LinkedRun.changes {base stop : Address} {s t : State} {xs : List Observation}
    {edits : ByteEdits} (h : LinkedRun base stop s xs t)
    (safe : ∀ w ∈ edits, ∀ o ∈ xs, Independent w.1 o) :
    LinkedRun base stop (changeBytes edits s) xs (changeBytes edits t) :=
  ByteEdits.both (P := fun u v => LinkedRun base stop u xs v) h
    (fun _ _ run w m => LinkedRun.commute run w.2 (safe w m))

namespace Clock
open Discv5.ShellNow.ARM64.System

theorem change_many {s t : State} {xs : List Discv5.ShellNow.ARM64.System.Observation}
    {api : Address} {abi : ABICompletion} {edits : ByteEdits}
    (e : Entry .macos api s) (h : Returned .macos s.pc api (continuation s) abi s xs t)
    (free : ∀ w ∈ edits, Elsewhere s w.1) :
    Returned .macos s.pc api (continuation s) abi (changeBytes edits s) xs (changeBytes edits t) := by
  induction edits generalizing s t with
  | nil => exact h
  | cons w ws ih =>
    have safe := free w (List.mem_cons_self ..)
    have entry := patch_entry e safe w.2
    obtain ⟨mid,front,last⟩ := split_at h xs.length
    rw [List.take_length] at front
    rw [List.drop_length] at last
    cases last with
    | done ret =>
      have pre := prefix_patch e front safe.code safe.stub safe.pointer safe.scratch w.2
      have full := pre.finish ret
      apply ih entry full
      intro x m
      have h := free x (List.mem_cons_of_mem w m)
      exact ⟨h.code,h.stub,h.pointer,h.scratch⟩

end Clock

end Discv5.ShellReceive.MacOS.ARM64
