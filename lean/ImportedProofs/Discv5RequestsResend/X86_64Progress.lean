import ImportedProofs.Discv5RequestsResend.X86_64Invariant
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

theorem enter_rule (o : Start l i a code initial) :
    Total (Step c) (Audit auth c) (.body .enter) initial (Inv l i a code initial (.inspect 0)) :=
  local_step o.path (save_stable o.space o.boot_save).actions ⟨o.head,o.origin⟩

theorem advance_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.next j) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .advance) s (Inv l i a code initial (.inspect (j.val+1))) := by
  obtain ⟨path,pins⟩ := Searching.next_slot w.1 o guard
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩ ⟨pins,w.2⟩

theorem leave_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.inspect 32) s) (guard : Guard initial s)
    (host : True) :
    Total (Step c) (Audit auth c) (.body .leave) s (Inv l i a code initial (.done)) := by
  obtain ⟨v,path,mem,abi⟩ := exit_exit o w.1 guard host
  apply local_step path
  · rw [mem]
    exact ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
  refine ⟨abi,?_⟩
  rw [mem]
  exact w.2

theorem idle_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.test j) s) (guard : Guard initial s)
    (read : True) (cond : marker (byteView initial.mem) l j.val ≠ 1)
    (no : active l (byteView initial.mem) a j.val = false) :
    Total (Step c) (Audit auth c) (.body (.test j)) s (Inv l i a code initial (.next j)) := by
  have here := w.1
  have flag : marker (byteView s.mem) l j.val = marker (byteView initial.mem) l j.val := w.2.scan.flag
  obtain ⟨path,pins⟩ := Searching.marker_step here o guard read flag
  have go : markerTarget (marker (byteView initial.mem) l j.val) = 42 := by
    simp [markerTarget,markerJump]; exact cond
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2.skip no⟩

theorem waiting_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.test j) s) (guard : Guard initial s)
    (read : True) (cond : marker (byteView initial.mem) l j.val = 1) :
    Total (Step c) (Audit auth c) (.body (.test j)) s (Inv l i a code initial (.node j)) := by
  have here := w.1
  have flag : marker (byteView s.mem) l j.val = marker (byteView initial.mem) l j.val := w.2.scan.flag
  obtain ⟨path,pins⟩ := Searching.marker_step here o guard read flag
  have go : markerTarget (marker (byteView initial.mem) l j.val) = 16 := by
    rw [cond]; rfl
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2⟩


end Discv5.RequestsResend.X86_64
