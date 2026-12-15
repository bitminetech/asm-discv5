import Proofs.Discv5ShellReceiveMacOSX86SlotTable
import Proofs.Discv5ShellReceiveMacOSSlotSeparation

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Action.X86_64 (Access)
open Discv5.Bucket.X86_64 (continuation)

set_option maxRecDepth 5000
set_option maxHeartbeats 3000000

variable {s t u v : Cpu} {api base stop : Val} {c : ClockReply} {exports : String → Val}
    {xs ys : List Access} {actions : List Action}

open Discv5.ShellReceive.MacOS.Imports

namespace Binding

def apartImage (i j : Image UInt8) :=
  let q := i.pointerSlot
  decide (ApartFromWord j.trampoline j.trampolineCode.length q ∧
    (q ≠ j.pointerSlot → ApartFromWord j.pointerSlot 8 q) ∧ ApartFromWord intelBinderSlot 8 q) &&
  (importCode j).all fun item => decide (ApartFromWord item.1 item.2.1.length q)

theorem checked_images : intelImages.all (fun i => intelImages.all (apartImage i)) = true := by
  decide +kernel

def Clear (stack : Val) (a : Val) :=
  WordApart (stack-16) a ∧ WordApart (stack-8) a

theorem rebased_apart {p q : Val} {n : Nat} (sep : ApartFromWord p n q) (base : Val)
    (j : Nat) (hj : j < n) :
    WordApart (rebaseAddress base q) (rebaseAddress base p + BitVec.ofNat 64 j) := by
  have shift (v : Val) : rebaseAddress base v = v + (base-intelLinkBase) := by
    simp only [rebaseAddress,BitVec.sub_eq_add_neg]
    ac_rfl
  rw [shift,shift]
  exact sep.shift _ j hj

theorem table_space (base stack : Val)
    (room : ∀ j ∈ intelImages, ∀ pending, (pending = true → j.eager = false) →
      Footprint base j pending (Clear stack)) : TableSpace base stack := by
  have facts (i j : Image UInt8) (hi : i ∈ intelImages) (hj : j ∈ intelImages) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checked_images i hi) j hj)
  have stub (i : Image UInt8) (hi : i ∈ intelImages)
      (j : Image UInt8) (hj : j ∈ intelImages) (k : Nat) (hk : k < j.trampolineCode.length) :
      Untouched base stack i (rebaseAddress base j.trampoline + BitVec.ofNat 64 k) := by
    have geom := of_decide_eq_true (facts i j hi hj).1
    exact ⟨rebased_apart geom.1 base k hk,(room j hj false (by simp)).stub k hk⟩
  refine ⟨stub,?_⟩
  intro i hi j hj diff pending lazy
  have geom := of_decide_eq_true (facts i j hi hj).1
  have sep := room j hj pending lazy
  refine ⟨stub i hi j hj,?_,?_,?_⟩
  · exact fun k hk => ⟨rebased_apart (geom.2.1 diff) base k hk,sep.pointer k hk⟩
  · intro unbound p bytes ins member k hk
    have code := of_decide_eq_true (List.all_eq_true.mp (facts i j hi hj).2 _ member)
    exact ⟨rebased_apart code base k hk,sep.code unbound p bytes ins member k hk⟩
  exact fun unbound k hk => ⟨rebased_apart geom.2.2 base k hk,sep.binderSlot unbound k hk⟩

end Binding

end Discv5.ShellReceive.MacOS.X86_64
