import Proofs.Discv5ShellReceiveMacOSArm64BinderFrame
import Proofs.Discv5ShellReceiveMacOSArm64CopyoutFrame
import Proofs.Discv5ShellReceiveMacOSArm64LinkedPeer

namespace Discv5.ShellReceive.MacOS.ARM64

open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOS.Imports
open Discv5.ShellSockaddr.ARM64 (Observation)

namespace Binding

variable {slide a sp : Address} {i : Image (BitVec 32)}

structure StubApart (slide : Address) (i : Image (BitVec 32)) (a : Address) : Prop where
  code : Apart a (i.trampoline + slide) 12
  slot : Apart a (i.pointerSlot + slide) 8

structure FirstApart (slide sp : Address) (i : Image (BitVec 32)) (a : Address) : Prop
    extends StubApart slide i a where
  helper : Apart a (i.helper + slide) 12
  common : Apart a (armCommon + slide) 24
  binder : Apart a (armBinderSlot + slide) 8
  parcel : Apart a (sp-16) 16

private theorem pure_access {pc : Address} (h : Apart a pc 4) :
    Independent a ⟨pc,none,none⟩ := ⟨h, by simp, by simp⟩

private theorem read_access {pc p : Address} {n : Nat} (h : Apart a pc 4) (r : Apart a p n) :
    Independent a ⟨pc,some (p,n),none⟩ := by
  refine ⟨h,?_,by simp⟩
  intro q k eq
  cases eq
  exact r

private theorem write_access {pc p : Address} {n : Nat} (h : Apart a pc 4) (w : Apart a p n) :
    Independent a ⟨pc,none,some (p,n)⟩ := by
  refine ⟨h,by simp,?_⟩
  intro q k eq
  cases eq
  exact w

private theorem start {pc : Address} {n : Nat} (h : Apart a pc n) (fit : 4 ≤ n) :
    Apart a pc 4 := fun j hj => h j (Nat.lt_of_lt_of_le hj fit)

theorem StubApart.safe (h : StubApart slide i a) :
    ∀ o ∈ trampolineTrace slide i, Independent a o := by
  intro o mem
  simp only [trampolineTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl
  · exact pure_access (start h.code (by decide))
  · exact read_access (h.code.subspan 4 4 (by decide)) h.slot
  · apply pure_access
    rw [BitVec.add_assoc (i.trampoline+slide)]
    exact h.code.subspan 8 4 (by decide)

theorem FirstApart.safe (h : FirstApart slide sp i a) :
    ∀ o ∈ firstTrace slide sp i, Independent a o := by
  intro o mem
  rcases List.mem_append.mp mem with first | common
  · rcases List.mem_append.mp first with stub | helper
    · exact h.toStubApart.safe o stub
    simp only [List.mem_cons,List.not_mem_nil,or_false] at helper
    rcases helper with rfl | rfl
    · exact read_access (start h.helper (by decide)) (h.helper.subspan 8 4 (by decide))
    · exact pure_access (h.helper.subspan 4 4 (by decide))
  simp only [commonTrace,List.mem_cons,List.not_mem_nil,or_false] at common
  rcases common with rfl | rfl | rfl | rfl | rfl | rfl
  · exact pure_access (start h.common (by decide))
  · exact pure_access (h.common.subspan 4 4 (by decide))
  · refine write_access ?_ h.parcel
    rw [BitVec.add_assoc (armCommon+slide)]
    exact h.common.subspan 8 4 (by decide)
  · exact pure_access (h.common.subspan 12 4 (by decide))
  · refine read_access ?_ h.binder
    rw [BitVec.add_assoc (armCommon+slide)]
    exact h.common.subspan 16 4 (by decide)
  · apply pure_access
    rw [BitVec.add_assoc (armCommon+slide),BitVec.add_assoc (armCommon+slide)]
    exact h.common.subspan 20 4 (by decide)

end Binding

end Discv5.ShellReceive.MacOS.ARM64
