import Proofs.Discv5ShellReceiveMacOSX86FirstUse
import Proofs.Discv5ShellReceiveMacOSX86IdleRun
import Proofs.Discv5ShellReceiveMacOSX86LinkedPeer

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports

namespace Binding

variable {base a sp : Val} {i : Image UInt8}

def CodeApart (a pc : Val) (size : Nat) :=
  ∀ j < size, pc + BitVec.ofNat 64 j ≠ a

theorem CodeApart.slice {pc : Val} {n : Nat} (h : CodeApart a pc n)
    (offset size : Nat) (fit : offset + size ≤ n) : CodeApart a (pc + BitVec.ofNat 64 offset) size := by
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h _ (by omega)

theorem CodeApart.start {pc : Val} {n m : Nat} (h : CodeApart a pc n) (fit : m ≤ n) :
    CodeApart a pc m := fun j hj => h j (Nat.lt_of_lt_of_le hj fit)

structure StubApart (base : Val) (i : Image UInt8) (a : Val) : Prop where
  code : CodeApart a (rebaseAddress base i.trampoline) 6
  slot : WordApart (rebaseAddress base i.pointerSlot) a

structure FirstApart (base sp : Val) (i : Image UInt8) (a : Val) : Prop
    extends StubApart base i a where
  helper : CodeApart a (rebaseAddress base i.helper) 10
  common : CodeApart a (rebaseAddress base intelCommon) 15
  binder : WordApart (rebaseAddress base intelBinderSlot) a
  index : WordApart (sp-8) a
  cookie : WordApart (sp-16) a

private theorem pure_access {pc : Val} {n : Nat} (h : CodeApart a pc n) :
    Independent a ⟨pc,n,none,none⟩ := ⟨h, by simp [ReadOutside], by simp [WriteOutside]⟩

private theorem read_access {pc p : Val} {n : Nat} (h : CodeApart a pc n) (r : WordApart p a) :
    Independent a ⟨pc,n,some (p,8),none⟩ := by
  refine ⟨h,?_,by simp [WriteOutside]⟩
  intro q k eq
  cases eq
  exact r

private theorem write_access {pc p : Val} {n : Nat} (h : CodeApart a pc n) (w : WordApart p a) :
    Independent a ⟨pc,n,none,some (p,8)⟩ := by
  refine ⟨h,by simp [ReadOutside],?_⟩
  intro q k eq
  cases eq
  exact w

theorem StubApart.safe (h : StubApart base i a) :
    Independent a (trampolineTrace base i) := read_access h.code h.slot

theorem FirstApart.safe (h : FirstApart base sp i a) :
    ∀ o ∈ firstTrace base sp i, Independent a o := by
  intro o mem
  simp only [firstTrace,helperTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.toStubApart.safe
  · exact write_access (h.helper.start (by decide)) h.index
  · exact pure_access (h.helper.slice 5 5 (by decide))
  · exact pure_access (h.common.start (by decide))
  · exact write_access (h.common.slice 7 2 (by decide)) h.cookie
  · exact read_access (h.common.slice 9 6 (by decide)) h.binder

end Binding

end Discv5.ShellReceive.MacOS.X86_64
