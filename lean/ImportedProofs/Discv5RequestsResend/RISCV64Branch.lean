import ImportedProofs.Discv5RequestsResend.RISCV64Progress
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

theorem self_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.inspect j.val) s) (guard : Guard p base initial s)
    (eq : (record l j.val).base = (record l a.val).base)
    (no : active l (ramView p initial) a j.val = false) :
    Total (Step c) (Audit c) (.body .self) s (Inv p base l i a code initial (.next j)) := by
  have here := w.1
  change Searching p base l a code initial j.val (sitePC base (loopSite j.val)) s at here
  rw [loopSite,if_neg (by omega)] at here
  have path := (self_run guard here.pc here.slot here.peer).1
  have pins := Searching.self_pins here (record l j.val).base (record l a.val).base
  have go : selfTarget (record l j.val).base (record l a.val).base = 49 := by
    simp [selfTarget,eq]
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.skip no⟩

theorem other_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.inspect j.val) s) (guard : Guard p base initial s)
    (eq : (record l j.val).base ≠ (record l a.val).base) :
    Total (Step c) (Audit c) (.body .self) s (Inv p base l i a code initial (.test j)) := by
  have here := w.1
  change Searching p base l a code initial j.val (sitePC base (loopSite j.val)) s at here
  rw [loopSite,if_neg (by omega)] at here
  have path := (self_run guard here.pc here.slot here.peer).1
  have pins := Searching.self_pins here (record l j.val).base (record l a.val).base
  have go : selfTarget (record l j.val).base (record l a.val).base = 22 := by
    simp [selfTarget,eq]
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2⟩

theorem different_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.nodeResult j) s) (guard : Guard p base initial s)
    (eq : (pair (ramView p initial) l j a 0) = 0)
    (no : active l (ramView p initial) a j.val = false) :
    Total (Step c) (Audit c) (.body .nodeResult) s (Inv p base l i a code initial (.next j)) := by
  have here := w.1
  have path := (nodeResult_run guard here.pc w.2.2).1
  have pins := Searching.nodeResult_pins here (pair (ramView p initial) l j a 0)
  have go : nodeResultTarget (pair (ramView p initial) l j a 0) = 49 := by
    rw [eq]; rfl
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.1.skip no⟩

theorem same_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.nodeResult j) s) (guard : Guard p base initial s)
    (eq : (pair (ramView p initial) l j a 0) = 1) :
    Total (Step c) (Audit c) (.body .nodeResult) s (Inv p base l i a code initial (.endpoint j)) := by
  have here := w.1
  have path := (nodeResult_run guard here.pc w.2.2).1
  have pins := Searching.nodeResult_pins here (pair (ramView p initial) l j a 0)
  have go : nodeResultTarget (pair (ramView p initial) l j a 0) = 30 := by
    rw [eq]; rfl
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.1⟩

theorem moved_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.endpointResult j) s) (guard : Guard p base initial s)
    (eq : (pair (ramView p initial) l j a 72) = 0)
    (no : active l (ramView p initial) a j.val = false) :
    Total (Step c) (Audit c) (.body .endpointResult) s (Inv p base l i a code initial (.next j)) := by
  have here := w.1
  have path := (endpointResult_run guard here.pc w.2.2).1
  have pins := Searching.endpointResult_pins here (pair (ramView p initial) l j a 72)
  have go : endpointResultTarget (pair (ramView p initial) l j a 72) = 49 := by
    rw [eq]; rfl
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.1.skip no⟩

theorem matchPeer_rule (o : Start p base l i a code initial)
    (w : Inv p base l i a code initial (.endpointResult j) s) (guard : Guard p base initial s)
    (eq : (pair (ramView p initial) l j a 72) = 1)
    (yes : active l (ramView p initial) a j.val = true) :
    Total (Step c) (Audit c) (.body .endpointResult) s (Inv p base l i a code initial (.ready j)) := by
  have here := w.1
  have path := (endpointResult_run guard here.pc w.2.2).1
  have pins := Searching.endpointResult_pins here (pair (ramView p initial) l j a 72)
  have go : endpointResultTarget (pair (ramView p initial) l j a 72) = 35 := by
    rw [eq]; rfl
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,⟨yes,w.2.1⟩⟩


end Discv5.RequestsResend.RISCV64
