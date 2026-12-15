import Proofs.Discv5ShellReceiveMacOSArm64BindingAccess

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (Observation)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

namespace Binding

variable {base stop binder api a : Address} {i : Image (BitVec 32)} {s t : State}
    {xs : List Observation}

def Handoff (base stop binder api : Address) (i : Image (BitVec 32))
    (s : State) (xs : List Observation) (t : State) : Prop :=
  let slide := base - Linked.base
  ∃ w, LinkedRun base stop s xs w ∧ w.status = .Running ∧ BinderEntry slide binder i w ∧
    w.mem.canWrite (i.pointerSlot+slide) 8 = true ∧ t = binderReturn slide api i w

theorem Resolve.handoff (h : Resolve base (base-Linked.base) binder api i s xs t)
    (member : i ∈ armImages) : Handoff base stop binder api i s xs t := by
  obtain ⟨w,run,last⟩ := h
  exact ⟨w,run.block member,last⟩

theorem Handoff.commute (h : Handoff base stop binder api i s xs t)
    (code : ∀ o ∈ xs, Independent a o) (slot : Apart a (i.pointerSlot+(base-Linked.base)) 8)
    (parcel : Apart a (t.sp-16) 16) (byte : BitVec 8) :
    Handoff base stop binder api i (patch s a byte) xs (patch t a byte) := by
  obtain ⟨w,run,live,entry,writable,rfl⟩ := h
  change Apart a (w.sp + 16 - 16) 16 at parcel
  rw [BitVec.add_sub_cancel] at parcel
  have index : Apart a w.sp 8 := fun j hj => parcel j (by omega)
  have cookie : Apart a (w.sp + 8) 8 := parcel.subspan 8 8 (by decide)
  refine ⟨_,LinkedRun.commute run byte code,live,⟨entry.executing,?_,?_⟩,?_,?_⟩
  · exact (patch_read64 _ _ _ byte index).trans entry.index
  · exact (patch_read64 _ _ _ byte cookie).trans entry.cookie
  · exact (patch_allPerm _ _ _ byte _ _).trans writable
  · unfold binderReturn
    simp only [patch, State.setMem, State.setPC, State.writeReg64, patch_write64 _ _ _ byte api slot]

theorem FirstUse.handoff (h : FirstUse (base-Linked.base) binder i s)
    (safe : FirstApart (base-Linked.base) s.sp i a) (api stop : Address) (byte : BitVec 8) :
    let slide := base-Linked.base
    let xs := firstTrace slide s.sp i
    let t := boundState slide binder api i s
    Handoff base stop binder api i s xs t ∧
      Handoff base stop binder api i (patch s a byte) xs (patch t a byte) ∧
      t.mem.cells a = s.mem.cells a := by
  have run := (first_use base api h).1.handoff (stop := stop) h.mapping.image
  have stack : (boundState (base-Linked.base) binder api i s).sp = s.sp := bound_registers.2.2.1
  refine ⟨run, run.commute safe.safe safe.slot ?_ byte, bound_outside ?_⟩
  · rw [show (binderReturn _ _ _ _).sp = s.sp from stack]
    exact safe.parcel
  · exact ⟨safe.slot.excludes,(safe.parcel.subspan 8 8 (by decide)).excludes,
      Apart.excludes (fun j hj => safe.parcel j (by omega))⟩

end Binding

end Discv5.ShellReceive.MacOS.ARM64
