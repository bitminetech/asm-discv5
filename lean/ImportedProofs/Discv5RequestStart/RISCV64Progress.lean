import ImportedProofs.Discv5RequestStart.RISCV64Invariant
noncomputable section

namespace Discv5.RequestStart.RISCV64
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

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 32}

variable {c : Driver p base l i a code initial}

theorem enter_rule (o : Start p base l i a code initial) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv p base l i a code initial (.inspect 0)) :=
  local_step o.path (save_stable o.space o.boot_save).actions ⟨o.head,rfl⟩

theorem advance_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.busy j) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .advance) s (Inv p base l i a code initial (.inspect (j.val+1))) := by
  obtain ⟨path,pins⟩ := Searching.next_slot w.1 o guard
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩ ⟨pins,w.2⟩

theorem full_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.inspect 32) s) (guard : Guard p base initial s)
    (host : ExitPlatform p initial (full base s) base)
    (all : vacant l (ramView p initial) = none) :
    Total (Step c) (Audit c) (.body .full) s (Inv p base l i a code initial (.done)) := by
  obtain ⟨v,path,mem,abi,res⟩ := full_exit o w.1.toPinned guard host
  apply local_step path
  · rw [mem]
    exact ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
  refine ⟨abi,?_,?_⟩
  · rw [reference,all]; exact res
  · rw [mem,w.2]
    exact .inl ⟨all,o.boot_save⟩

theorem skip_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.inspect j.val) s) (guard : Guard p base initial s)
    (read : ByteRead p (put s .nextPC (fallPC base 24)) ((record l j.val).base+124#64)) (cond : marker (ramView p initial) l j.val ≠ 0) :
    Total (Step c) (Audit c) (.body (.test j.val)) s (Inv p base l i a code initial (.busy j)) := by
  have here := w.1
  change Searching p base l a code initial j.val (sitePC base (loopSite j.val)) s at here
  rw [loopSite,if_neg (by omega)] at here
  have flag : marker (ramView p s) l j.val = marker (ramView p initial) l j.val := by
    rw [w.2]
    exact marker_same (o.origin.records j)
  obtain ⟨path,pins⟩ := Searching.marker_step here o guard read flag
  have go : markerTarget (marker (ramView p initial) l j.val) = 26 := by
    simp [markerTarget,markerJump]; exact cond
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2⟩

theorem choose_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.inspect j.val) s) (guard : Guard p base initial s)
    (read : ByteRead p (put s .nextPC (fallPC base 24)) ((record l j.val).base+124#64)) (cond : vacant l (ramView p initial) = some j.val) :
    Total (Step c) (Audit c) (.body (.test j.val)) s (Inv p base l i a code initial (.free j)) := by
  have here := w.1
  change Searching p base l a code initial j.val (sitePC base (loopSite j.val)) s at here
  rw [loopSite,if_neg (by omega)] at here
  have flag : marker (ramView p s) l j.val = marker (ramView p initial) l j.val := by
    rw [w.2]
    exact marker_same (o.origin.records j)
  obtain ⟨path,pins⟩ := Searching.marker_step here o guard read flag
  have go : markerTarget (marker (ramView p initial) l j.val) = 31 := by
    rw [(first_free cond).2.1]; rfl
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins.toPinned,cond,w.2⟩


end Discv5.RequestStart.RISCV64
