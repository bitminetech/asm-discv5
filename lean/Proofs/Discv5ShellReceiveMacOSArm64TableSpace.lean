import Proofs.Discv5ShellReceiveMacOSArm64SlotTable
import Proofs.Discv5ShellReceiveMacOSSlotSeparation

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

variable {slide stack : Address} {i j : Image (BitVec 32)} {pending : Bool}

def apartImage (i j : Image (BitVec 32)) :=
  let q := i.pointerSlot
  decide (ApartFromWord j.trampoline 12 q ∧
    (q ≠ j.pointerSlot → ApartFromWord j.pointerSlot 8 q) ∧
    ApartFromWord j.helper 12 q ∧ ApartFromWord armBinderSlot 8 q) &&
  (importSites j).all fun site => decide (ApartFromWord site.1 4 q)

theorem checked_images : armImages.all (fun i => armImages.all (apartImage i)) = true := by
  decide +kernel

def Clear (stack : Address) (a : Address) :=
  ¬Within (stack-16+8) 8 a ∧ ¬Within (stack-16) 8 a

theorem table_space (slide stack : Address)
    (room : ∀ j ∈ armImages, ∀ pending, (pending = true → j.eager = false) →
      Footprint slide j pending (Clear stack)) : TableSpace slide stack := by
  have facts (i j : Image (BitVec 32)) (hi : i ∈ armImages) (hj : j ∈ armImages) :=
    Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp checked_images i hi) j hj)
  have stub (i : Image (BitVec 32)) (hi : i ∈ armImages)
      (j : Image (BitVec 32)) (hj : j ∈ armImages) (k : Fin 3) :
      Cover (Untouched slide stack i) (j.trampoline+BitVec.ofNat 64 (4*k.val)+slide) 4 := by
    have geom := of_decide_eq_true (facts i j hi hj).1
    intro u hu
    refine ⟨?_,(room j hj false (by simp)).stub k u hu⟩
    rintro ⟨v,hv,eq⟩
    rw [BitVec.add_assoc j.trampoline,BitVec.add_comm (BitVec.ofNat 64 (4*k.val)) slide,
      ← BitVec.add_assoc j.trampoline] at eq
    exact geom.1.offset slide (4*k.val) 4 (by omega) u hu v hv eq
  refine ⟨stub,?_⟩
  intro i hi j hj diff pending lazy
  have geom := of_decide_eq_true (facts i j hi hj).1
  have sep := room j hj pending lazy
  refine ⟨stub i hi j hj,?_,?_,?_,?_⟩
  · intro u hu
    refine ⟨?_,sep.pointer u hu⟩
    rintro ⟨v,hv,eq⟩
    exact (geom.2.1 diff).shift slide u hu v hv eq
  · intro unbound p word member u hu
    refine ⟨?_,sep.code unbound p word member u hu⟩
    rintro ⟨v,hv,eq⟩
    have code := of_decide_eq_true (List.all_eq_true.mp (facts i j hi hj).2 _ member)
    exact code.shift slide u hu v hv eq
  · intro unbound u hu
    refine ⟨?_,sep.literal unbound u hu⟩
    rintro ⟨v,hv,eq⟩
    exact geom.2.2.1.offset slide 8 4 (by decide) u hu v hv eq
  · intro unbound u hu
    refine ⟨?_,sep.binderSlot unbound u hu⟩
    rintro ⟨v,hv,eq⟩
    exact geom.2.2.2.shift slide u hu v hv eq

end Binding

end Discv5.ShellReceive.MacOS.ARM64
