import ImportedProofs.Discv5RequestsResend.X86_64Progress
namespace Discv5.RequestsResend.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Fin 32} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem self_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.inspect j.val) s) (guard : Guard initial s)
    (eq : (record l j.val).base = (record l a.val).base)
    (no : active l (byteView initial.mem) a j.val = false) :
    Total (Step c) (Audit auth c) (.body .self) s (Inv l i a code initial (.next j)) := by
  have here := w.1
  change Searching l a code initial j.val (sitePC initial.rip (loopSite j.val)) s at here
  rw [loopSite,if_neg (by omega)] at here
  have path := (self_run o.entry (here.cursor o guard) here.slot here.peer (o.valid _)).1
  have pins := Searching.self_pins here (record l j.val).base (record l a.val).base
  have go : selfTarget (record l j.val).base (record l a.val).base = 42 := by
    simp [selfTarget,eq]
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.skip no⟩

theorem other_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.inspect j.val) s) (guard : Guard initial s)
    (eq : (record l j.val).base ≠ (record l a.val).base) :
    Total (Step c) (Audit auth c) (.body .self) s (Inv l i a code initial (.test j)) := by
  have here := w.1
  change Searching l a code initial j.val (sitePC initial.rip (loopSite j.val)) s at here
  rw [loopSite,if_neg (by omega)] at here
  have path := (self_run o.entry (here.cursor o guard) here.slot here.peer (o.valid _)).1
  have pins := Searching.self_pins here (record l j.val).base (record l a.val).base
  have go : selfTarget (record l j.val).base (record l a.val).base = 14 := by
    simp [selfTarget,eq]
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2⟩

theorem different_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.nodeResult j) s) (guard : Guard initial s)
    (eq : (pair (byteView initial.mem) l j a 0) = 0)
    (no : active l (byteView initial.mem) a j.val = false) :
    Total (Step c) (Audit auth c) (.body .nodeResult) s (Inv l i a code initial (.next j)) := by
  have here := w.1
  have path := (nodeResult_run o.entry (here.cursor o guard) w.2.2 (o.valid _)).1
  have pins := Searching.nodeResult_pins here (pair (byteView initial.mem) l j a 0)
  have go : nodeResultTarget (pair (byteView initial.mem) l j a 0) = 42 := by
    rw [eq]; rfl
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.1.skip no⟩

theorem same_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.nodeResult j) s) (guard : Guard initial s)
    (eq : (pair (byteView initial.mem) l j a 0) = 1) :
    Total (Step c) (Audit auth c) (.body .nodeResult) s (Inv l i a code initial (.endpoint j)) := by
  have here := w.1
  have path := (nodeResult_run o.entry (here.cursor o guard) w.2.2 (o.valid _)).1
  have pins := Searching.nodeResult_pins here (pair (byteView initial.mem) l j a 0)
  have go : nodeResultTarget (pair (byteView initial.mem) l j a 0) = 22 := by
    rw [eq]; rfl
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.1⟩

theorem moved_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.endpointResult j) s) (guard : Guard initial s)
    (eq : (pair (byteView initial.mem) l j a 72) = 0)
    (no : active l (byteView initial.mem) a j.val = false) :
    Total (Step c) (Audit auth c) (.body .endpointResult) s (Inv l i a code initial (.next j)) := by
  have here := w.1
  have path := (endpointResult_run o.entry (here.cursor o guard) w.2.2 (o.valid _)).1
  have pins := Searching.endpointResult_pins here (pair (byteView initial.mem) l j a 72)
  have go : endpointResultTarget (pair (byteView initial.mem) l j a 72) = 42 := by
    rw [eq]; rfl
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.1.skip no⟩

theorem matchPeer_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.endpointResult j) s) (guard : Guard initial s)
    (eq : (pair (byteView initial.mem) l j a 72) = 1)
    (yes : active l (byteView initial.mem) a j.val = true) :
    Total (Step c) (Audit auth c) (.body .endpointResult) s (Inv l i a code initial (.ready j)) := by
  have here := w.1
  have path := (endpointResult_run o.entry (here.cursor o guard) w.2.2 (o.valid _)).1
  have pins := Searching.endpointResult_pins here (pair (byteView initial.mem) l j a 72)
  have go : endpointResultTarget (pair (byteView initial.mem) l j a 72) = 28 := by
    rw [eq]; rfl
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,⟨yes,w.2.1⟩⟩


end Discv5.RequestsResend.X86_64
