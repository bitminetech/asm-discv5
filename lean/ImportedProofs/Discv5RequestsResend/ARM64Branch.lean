import ImportedProofs.Discv5RequestsResend.ARM64Progress
namespace Discv5.RequestsResend.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem self_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.inspect j.val) s) (guard : Guard initial s)
    (eq : (record l j.val).base = (record l a.val).base)
    (no : active l initial.mem a j.val = false) :
    Total (Step c) (Audit c) (.body .self) s (Inv l i a code initial (.next j)) := by
  have here := w.1
  change Searching l a code initial j.val (sitePC initial.pc (loopSite j.val)) s at here
  rw [loopSite,if_neg (by omega)] at here
  have path := (self_run o.entry (here.cursor o guard) here.slot here.peer).1
  have pins := Searching.self_pins here (record l j.val).base (record l a.val).base
  have go : selfTarget (record l j.val).base (record l a.val).base = 45 := by
    simp [selfTarget,eq]
  rw [go] at pins
  exact local_step path (fun _ => rfl) ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.skip no⟩

theorem other_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.inspect j.val) s) (guard : Guard initial s)
    (eq : (record l j.val).base ≠ (record l a.val).base) :
    Total (Step c) (Audit c) (.body .self) s (Inv l i a code initial (.test j)) := by
  have here := w.1
  change Searching l a code initial j.val (sitePC initial.pc (loopSite j.val)) s at here
  rw [loopSite,if_neg (by omega)] at here
  have path := (self_run o.entry (here.cursor o guard) here.slot here.peer).1
  have pins := Searching.self_pins here (record l j.val).base (record l a.val).base
  have go : selfTarget (record l j.val).base (record l a.val).base = 18 := by
    simp [selfTarget,eq]
  rw [go] at pins
  exact local_step path (fun _ => rfl) ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2⟩

theorem different_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.nodeResult j) s) (guard : Guard initial s)
    (eq : (pair initial.mem l j a 0) = 0)
    (no : active l initial.mem a j.val = false) :
    Total (Step c) (Audit c) (.body .nodeResult) s (Inv l i a code initial (.next j)) := by
  have here := w.1
  have path := (nodeResult_run o.entry (here.cursor o guard) w.2.2).1
  have pins := Searching.nodeResult_pins here (pair initial.mem l j a 0)
  have go : nodeResultTarget (pair initial.mem l j a 0) = 45 := by
    rw [eq]; rfl
  rw [go] at pins
  exact local_step path (fun _ => rfl) ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.1.skip no⟩

theorem same_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.nodeResult j) s) (guard : Guard initial s)
    (eq : (pair initial.mem l j a 0) = 1) :
    Total (Step c) (Audit c) (.body .nodeResult) s (Inv l i a code initial (.endpoint j)) := by
  have here := w.1
  have path := (nodeResult_run o.entry (here.cursor o guard) w.2.2).1
  have pins := Searching.nodeResult_pins here (pair initial.mem l j a 0)
  have go : nodeResultTarget (pair initial.mem l j a 0) = 26 := by
    rw [eq]; rfl
  rw [go] at pins
  exact local_step path (fun _ => rfl) ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.1⟩

theorem moved_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.endpointResult j) s) (guard : Guard initial s)
    (eq : (pair initial.mem l j a 72) = 0)
    (no : active l initial.mem a j.val = false) :
    Total (Step c) (Audit c) (.body .endpointResult) s (Inv l i a code initial (.next j)) := by
  have here := w.1
  have path := (endpointResult_run o.entry (here.cursor o guard) w.2.2).1
  have pins := Searching.endpointResult_pins here (pair initial.mem l j a 72)
  have go : endpointResultTarget (pair initial.mem l j a 72) = 45 := by
    rw [eq]; rfl
  rw [go] at pins
  exact local_step path (fun _ => rfl) ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.1.skip no⟩

theorem matchPeer_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.endpointResult j) s) (guard : Guard initial s)
    (eq : (pair initial.mem l j a 72) = 1)
    (yes : active l initial.mem a j.val = true) :
    Total (Step c) (Audit c) (.body .endpointResult) s (Inv l i a code initial (.ready j)) := by
  have here := w.1
  have path := (endpointResult_run o.entry (here.cursor o guard) w.2.2).1
  have pins := Searching.endpointResult_pins here (pair initial.mem l j a 72)
  have go : endpointResultTarget (pair initial.mem l j a 72) = 31 := by
    rw [eq]; rfl
  rw [go] at pins
  exact local_step path (fun _ => rfl) ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,⟨yes,w.2.1⟩⟩


end Discv5.RequestsResend.ARM64
