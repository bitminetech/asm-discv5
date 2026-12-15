import Proofs.Discv5ShellReceiveMacOSX86NestedSlot

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSend.X86_64.Linux (patch_outside)

namespace Binding

variable {stack : Val} {i : Image UInt8} {edits : ByteEdits}


open Discv5.Bucket.X86_64 (writeN_outside)

theorem writeN_equal (m n : Mem) (p v : Val) (k : Nat) {a : Val}
    (same : m.read a = n.read a ∨ ∃ j < k, a = p + BitVec.ofNat 64 j) :
    (m.writeN p v k).read a = (n.writeN p v k).read a := by
  induction k generalizing p v m n with
  | zero => exact same.resolve_right (by simp)
  | succ k ih =>
    apply ih
    by_cases eq : a = p
    · left
      rw [eq,Mem.read_write_same,Mem.read_write_same]
    rcases same with h | ⟨_|j,hj,h⟩
    · left
      rw [Mem.read_write_ne _ _ _ _ eq,Mem.read_write_ne _ _ _ _ eq,h]
    · simp at h;contradiction
    right
    refine ⟨j,by omega,?_⟩
    rw [h,BitVec.add_assoc,Nat.add_comm j,BitVec.ofNat_add];rfl

def spills (m : Mem) (stack fd link : Val) :=
  (m.writeN (stack-8) fd 8).writeN (stack-16) link 8

theorem spill_overlay (edits : ByteEdits) (m : Mem) (stack fd link : Val) :
    SameBytes (overlay (trim stack edits) (spills m stack fd link))
      (spills (overlay edits m) stack fd link) := by
  unfold spills
  rw [← overlay_write (trim stack edits) (stack-16) link 8 _ (fun _ h => (trim_mem h).2.1),
    ← overlay_write (trim stack edits) (stack-8) fd 8 _ (fun _ h => (trim_mem h).2.2)]
  intro a
  apply writeN_equal
  by_cases lo : WordApart (stack-16) a
  · left
    apply writeN_equal
    by_cases hi : WordApart (stack-8) a
    · exact .inl (trim_eq stack edits m ⟨lo,hi⟩)
    exact .inr (by simpa [WordApart] using hi)
  exact .inr (by simpa [WordApart] using lo)

end Binding

end Discv5.ShellReceive.MacOS.X86_64
