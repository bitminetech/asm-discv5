import ImportedProofs.Discv5SendMessage.ARM64Resident
import ImportedProofs.Discv5RequestsResend.ARM64Invariant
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

private theorem saved_permissions (m : Memory) (addr q : Address) (bytes : List (BitVec 8)) :
    (m.writeBytes addr bytes).perm q = m.perm q := by
  induction bytes generalizing m addr with
  | nil => rfl
  | cons b bs ih =>
    rw [Memory.writeBytes,ih,SendMessage.ARM64.byte_perm]

theorem enter_rule (o : Start l i a code initial) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv l i a code initial (.inspect 0)) :=
  local_step o.path (fun q => saved_permissions initial.mem (stack initial).base q (savedBytes initial 6))
    (save_stable o.space o.boot_save).actions ⟨o.head,o.origin⟩

theorem advance_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.next j) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .advance) s (Inv l i a code initial (.inspect (j.val+1))) := by
  obtain ⟨path,pins⟩ := Searching.next_slot w.1 o guard
  exact local_step path (fun _ => rfl) ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩ ⟨pins,w.2⟩

theorem leave_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.inspect 32) s) (guard : Guard initial s)
    (host : ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true) :
    Total (Step c) (Audit c) (.body .leave) s (Inv l i a code initial (.done)) := by
  obtain ⟨v,path,mem,abi⟩ := exit_exit o w.1 guard host
  apply local_step path
  · rw [mem]; exact fun _ => rfl
  · rw [mem]
    exact ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
  refine ⟨abi,?_⟩
  rw [mem]
  exact w.2

theorem idle_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.test j) s) (guard : Guard initial s)
    (read : s.mem.canRead ((record l j.val).base+124) 1 = true) (cond : marker initial.mem l j.val ≠ 1)
    (no : active l initial.mem a j.val = false) :
    Total (Step c) (Audit c) (.body (.test j)) s (Inv l i a code initial (.next j)) := by
  have here := w.1
  have flag : marker s.mem l j.val = marker initial.mem l j.val := w.2.scan.flag
  obtain ⟨path,pins⟩ := Searching.marker_step here o guard read flag
  have go : markerTarget (marker initial.mem l j.val) = 45 := by
    simp [markerTarget,markerJump]; exact cond
  rw [go] at pins
  exact local_step path (fun _ => rfl) ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.skip no⟩

theorem waiting_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.test j) s) (guard : Guard initial s)
    (read : s.mem.canRead ((record l j.val).base+124) 1 = true) (cond : marker initial.mem l j.val = 1) :
    Total (Step c) (Audit c) (.body (.test j)) s (Inv l i a code initial (.node j)) := by
  have here := w.1
  have flag : marker s.mem l j.val = marker initial.mem l j.val := w.2.scan.flag
  obtain ⟨path,pins⟩ := Searching.marker_step here o guard read flag
  have go : markerTarget (marker initial.mem l j.val) = 21 := by
    rw [cond]; rfl
  rw [go] at pins
  exact local_step path (fun _ => rfl) ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2⟩


end Discv5.RequestsResend.ARM64
