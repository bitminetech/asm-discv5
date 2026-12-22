import ImportedProofs.Discv5RequestsResend.RISCV64Invariant
noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open Reply (upper)
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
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

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

theorem enter_rule (o : Start p base l i a code initial) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv p base l i a code initial (.inspect 0)) :=
  local_step o.path (save_stable o.space o.boot_save).actions ⟨o.head,o.origin⟩

theorem advance_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.next j) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .advance) s (Inv p base l i a code initial (.inspect (j.val+1))) := by
  obtain ⟨path,pins⟩ := Searching.next_slot w.1 o guard
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩ ⟨pins,w.2⟩

theorem leave_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.inspect 32) s) (guard : Guard p base initial s)
    (host : ExitPlatform p initial s base) :
    Total (Step c) (Audit c) (.body .leave) s (Inv p base l i a code initial (.done)) := by
  obtain ⟨v,path,mem,abi,native⟩ := exit_exit o w.1 guard host
  apply local_step path
  · rw [mem]
    exact ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
  refine ⟨abi,?_,native⟩
  rw [mem]
  exact w.2

theorem idle_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.test j) s) (guard : Guard p base initial s)
    (read : ByteRead p (put s .nextPC (fallPC base 22)) ((record l j.val).base+124#64)) (cond : marker (ramView p initial) l j.val ≠ 1)
    (no : active l (ramView p initial) a j.val = false) :
    Total (Step c) (Audit c) (.body (.test j)) s (Inv p base l i a code initial (.next j)) := by
  have here := w.1
  have flag : marker (ramView p s) l j.val = marker (ramView p initial) l j.val := w.2.scan.flag
  obtain ⟨path,pins⟩ := Searching.marker_step here o guard read flag
  have go : markerTarget (marker (ramView p initial) l j.val) = 49 := by
    simp [markerTarget,markerJump]; exact cond
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.skip no⟩

theorem waiting_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.test j) s) (guard : Guard p base initial s)
    (read : ByteRead p (put s .nextPC (fallPC base 22)) ((record l j.val).base+124#64)) (cond : marker (ramView p initial) l j.val = 1) :
    Total (Step c) (Audit c) (.body (.test j)) s (Inv p base l i a code initial (.node j)) := by
  have here := w.1
  have flag : marker (ramView p s) l j.val = marker (ramView p initial) l j.val := w.2.scan.flag
  obtain ⟨path,pins⟩ := Searching.marker_step here o guard read flag
  have go : markerTarget (marker (ramView p initial) l j.val) = 25 := by
    rw [cond]; rfl
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2⟩


end Discv5.RequestsResend.RISCV64
