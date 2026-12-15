import Proofs.Discv5ShellReceiveMacOSArm64PhysicalPeer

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

namespace Clock
open Discv5.ShellNow.ARM64.System

variable {s t : State} {api a : Address} {edits : ByteEdits} {exports : String → Address}
    {p : ProcessView} {abi : ABICompletion}
    {path : List Discv5.ShellNow.ARM64.System.Observation}

theorem edited_entry (e : Entry .macos api s) (safe : ∀ w ∈ edits, Elsewhere s w.1)
    (away : Elsewhere s a) :
    let u := changeBytes edits s
    Entry .macos api u ∧ u.pc = s.pc ∧ continuation u = continuation s ∧ Elsewhere u a := by
  induction edits generalizing s with
  | nil => exact ⟨e,rfl,rfl,away⟩
  | cons w ws ih =>
    have base := patch_entry e (safe w (List.mem_cons_self ..)) w.2
    apply ih base
    · intro v m
      have grant := safe v (List.mem_cons_of_mem w m)
      exact ⟨grant.code,grant.stub,grant.pointer,grant.scratch⟩
    exact ⟨away.code,away.stub,away.pointer,away.scratch⟩

theorem edited_shift (e : WaitLoans s api exports p)
    (safe : ∀ w ∈ edits, Elsewhere (Now.childState s) w.1)
    (away : Elsewhere (Now.childState s) a)
    (h : Portion s api abi (changeBytes edits (Now.childState s)) path t) (b : BitVec 8) :
    Portion s api abi (patch (changeBytes edits (Now.childState s)) a b) path (patch t a b) := by
  have grant := Now.clock_grant e.clock e.live e.ordinary.idle.image e.save
  obtain ⟨entry,pc,link,here⟩ := edited_entry grant safe away
  unfold Portion at h ⊢
  rw [← pc.trans (links e).1,← link.trans (links e).2] at h ⊢
  exact prefix_patch entry h here.code here.stub here.pointer here.scratch b

theorem edited_full (e : WaitLoans s api exports p)
    (safe : ∀ w ∈ edits, Elsewhere (Now.childState s) w.1)
    (away : Elsewhere (Now.childState s) a)
    (h : Complete s api abi (changeBytes edits (Now.childState s)) path t) (b : BitVec 8) :
    Complete s api abi (patch (changeBytes edits (Now.childState s)) a b) path (patch t a b) := by
  obtain ⟨mid,front,last⟩ := split_at h path.length
  rw [List.take_length] at front
  rw [List.drop_length] at last
  cases last with
  | done ret => exact (edited_shift e safe away front b).finish ret

end Clock

end Discv5.ShellReceive.MacOS.ARM64
