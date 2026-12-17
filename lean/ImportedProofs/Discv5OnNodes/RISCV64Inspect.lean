import ImportedProofs.Discv5OnNodes.RISCV64List

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

variable {c : Driver p base l i d code initial}

theorem inspect_rule (o : Start p base l i d code initial)
    (hit : OnNodes.Child i.query j x)
    (w : Inv p base l i d code initial (.inspect j) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .inspect) s (Inv p base l i d code initial (.advance j x)) := by
  have h := w.1
  have row := w.2.2
  obtain ⟨path,_⟩ := items_run guard h.pc row.index row.limit
  have step := travel_items base (num j) (num (stop i.query)) s
  have pins := step.pins h (branch_pc _ _)
  have strict := (inspect_lt o.before.decoded.valid (accepted w.2.1.choose_spec.1.selected).2.2.1 hit.bounds.1.le).mpr hit.bounds.1
  have pick : itemsNext (num j) (num (stop i.query)) = 69 := by
    simp [itemsNext]; exact strict
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,w.2.1,⟨by rw [itemsState,branch_other _ _ _ (by decide) (by decide)]; exact row.request,
      by rw [itemsState,branch_other _ _ _ (by decide) (by decide)]; exact row.index,
      by rw [itemsState,branch_other _ _ _ (by decide) (by decide)]; exact row.limit,
      by rw [itemsState,branch_other _ _ _ (by decide) (by decide)]; exact row.origin,
      by rw [itemsState,branch_other _ _ _ (by decide) (by decide)]; exact row.lookup,
      by rw [itemsState,branch_other _ _ _ (by decide) (by decide)]; exact row.count⟩⟩

theorem finished_rule (_o : Start p base l i d code initial)
    (w : Inv p base l i d code initial (.inspect (stop i.query)) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .inspect) s (Inv p base l i d code initial .known) := by
  have h := w.1
  have row := w.2.2
  obtain ⟨path,_⟩ := items_run guard h.pc row.index row.limit
  have step := travel_items base (num (stop i.query)) (num (stop i.query)) s
  have pins := step.pins h (branch_pc _ _)
  have pick : itemsNext (num (stop i.query)) (num (stop i.query)) = 79 := by
    simp [itemsNext]
  rw [pick] at pins
  apply local_step path (by intro e; cases e)
  exact ⟨pins,w.2.1,by rw [itemsState,branch_other _ _ _ (by decide) (by decide)]; exact row.request,
    by rw [itemsState,branch_other _ _ _ (by decide) (by decide)]; exact row.count⟩

theorem again_rule (_o : Start p base l i d code initial)
    (w : Inv p base l i d code initial (.again j) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .again) s (Inv p base l i d code initial (.inspect j)) := by
  have h := w.1
  have row := w.2.2
  obtain ⟨path,_⟩ := repeatChild_run guard h.pc
  have step := travel_repeatChild base s
  have pins := step.pins h (branch_pc _ _)
  apply local_step path (by intro e; cases e)
  exact ⟨pins,w.2.1,⟨by rw [repeatChildState,branch_other _ _ _ (by decide) (by decide)]; exact row.request,
      by rw [repeatChildState,branch_other _ _ _ (by decide) (by decide)]; exact row.index,
      by rw [repeatChildState,branch_other _ _ _ (by decide) (by decide)]; exact row.limit,
      by rw [repeatChildState,branch_other _ _ _ (by decide) (by decide)]; exact row.origin,
      by rw [repeatChildState,branch_other _ _ _ (by decide) (by decide)]; exact row.lookup,
      by rw [repeatChildState,branch_other _ _ _ (by decide) (by decide)]; exact row.count⟩⟩

end Discv5.OnNodes.RISCV64
