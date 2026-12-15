import Proofs.Discv5ShellReceiveMacOSImports

namespace Discv5.ShellReceive.MacOS

open Discv5.Baseline

namespace Imports

abbrev Pending := Address → Bool

def clearSlot (pending : Pending) (slot : Address) : Pending :=
  fun p => if p = slot then false else pending p

theorem clear_here (pending : Pending) (slot : Address) : clearSlot pending slot slot = false :=
  if_pos rfl

theorem clear_done {pending : Pending} {slot : Address} (bound : pending slot = false) :
    clearSlot pending slot = pending := by
  funext p
  unfold clearSlot
  split
  · subst p; exact bound.symm
  rfl

def Shared {α : Type} (images : List (Image α)) :=
  ∀ i ∈ images, ∀ j ∈ images, i.pointerSlot = j.pointerSlot →
    i.symbol = j.symbol ∧ i.helper = j.helper ∧ i.bindIndex = j.bindIndex

theorem shared_of_check {α : Type} {images : List (Image α)}
    (check : images.all (fun i => images.all (fun j => decide (i.pointerSlot = j.pointerSlot →
      i.symbol = j.symbol ∧ i.helper = j.helper ∧ i.bindIndex = j.bindIndex))) = true) :
    Shared images := by
  intro i hi j hj
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check i hi) j hj)

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000

theorem arm_shared : Shared armImages := shared_of_check (by decide +kernel)
theorem intel_shared : Shared intelImages := shared_of_check (by decide +kernel)

end Imports

end Discv5.ShellReceive.MacOS
