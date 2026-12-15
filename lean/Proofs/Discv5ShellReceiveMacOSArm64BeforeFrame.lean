import Proofs.Discv5ShellReceiveMacOSArm64LoadFirst
import Proofs.Discv5ShellReceiveMacOSArm64Changes
import Proofs.Discv5ENREndpointARM64Memory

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

open Discv5.ShellSockaddr.ARM64 (Within)
open Discv5.Bucket.ARM64 (saved_length)

theorem changed_cell (edits : ByteEdits) {s t : State} {p : Address}
    (h : t.mem.cells p = s.mem.cells p) :
    (changeBytes edits t).mem.cells p = (changeBytes edits s).mem.cells p := by
  refine ByteEdits.both (P := fun v u : State => v.mem.cells p = u.mem.cells p) h ?_
  intro v u step w _
  by_cases eq : p = w.1
  · rw [← eq]
    simp only [patch,State.setMem,Memory.write8,Memory.rawPerm,step]
  simp only [patch,State.setMem,Memory.write8,if_neg eq,step]

theorem changed_perm (s : State) (edits : ByteEdits) (test : Option Perm → Bool)
    (a : Address) (n : Nat) :
    (changeBytes edits s).mem.allPerm test a n = s.mem.allPerm test a n := by
  refine ByteEdits.preserve (P := fun v : State => v.mem.allPerm test a n = s.mem.allPerm test a n)
    rfl ?_
  intro v step w _
  exact (patch_allPerm v.mem w.1 a w.2 test n).trans step

namespace Timer

def SaveByte (s : State) (a : Address) :=
  Within (savedBase s) 64 a ∨ Within (Now.stackBase s) 64 a

theorem BeforeImport.frame {s t : State} {exports : String → Address} {api : Address}
    {samples : ClockSamples} {tr : Trace} (h : BeforeImport s exports api samples tr t)
    (edits : ByteEdits) :
    (∀ a, ¬ SaveByte s a → (changeBytes edits t).mem.cells a = (changeBytes edits s).mem.cells a) ∧
    (∀ test a n, (changeBytes edits t).mem.allPerm test a n =
      (changeBytes edits s).mem.allPerm test a n) := by
  suffices base : Changes (SaveByte s) s.mem t.mem by
    refine ⟨fun a away => changed_cell edits (base.cells a away),?_⟩
    intro test a n
    rw [changed_perm, changed_perm, base.perms]
  rw [h.2.2.2.2.2,Now.afterSaves]
  refine ((Changes.refl _ _).bytes _ ?_).bytes _ ?_
  · rw [saved_length]
    exact fun i hi => Or.inl ⟨i,hi,rfl⟩
  · rw [saved_length]
    exact fun i hi => Or.inr ⟨i,hi,rfl⟩

end Timer

end Discv5.ShellReceive.MacOS.ARM64
