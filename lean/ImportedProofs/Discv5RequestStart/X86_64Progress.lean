import ImportedProofs.Discv5RequestStart.X86_64Invariant
namespace Discv5.RequestStart.X86_64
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

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

variable {c : Driver l i a code initial}

theorem enter_rule (o : Start l i a code initial) :
    Total (Step c) (Audit auth c) (.body .enter) initial (Inv l i a code initial (.inspect 0)) :=
  local_step o.path (save_stable o.space o.boot_save).actions ⟨o.head,rfl⟩

theorem advance_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.busy j) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .advance) s (Inv l i a code initial (.inspect (j.val+1))) := by
  obtain ⟨path,pins⟩ := Searching.next_slot w.1 o guard
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩ ⟨pins,w.2⟩

theorem full_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.inspect 32) s) (guard : Guard initial s)
    (host : True)
    (all : vacant l (byteView initial.mem) = none) :
    Total (Step c) (Audit auth c) (.body .full) s (Inv l i a code initial (.done)) := by
  obtain ⟨v,path,mem,abi,res⟩ := full_exit o w.1.toPinned guard host
  apply local_step path
  · rw [mem]
    exact ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
  refine ⟨abi,?_,?_⟩
  · rw [reference,all]; exact res
  · rw [mem,w.2]
    exact .inl ⟨all,o.boot_save⟩

theorem skip_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.inspect j.val) s) (guard : Guard initial s)
    (read : True) (cond : marker (byteView initial.mem) l j.val ≠ 0) :
    Total (Step c) (Audit auth c) (.body (.test j.val)) s (Inv l i a code initial (.busy j)) := by
  have here := w.1
  change Searching l a code initial j.val (sitePC initial.rip (loopSite j.val)) s at here
  rw [loopSite,if_neg (by omega)] at here
  have flag : marker (byteView s.mem) l j.val = marker (byteView initial.mem) l j.val := by
    rw [w.2]
    exact marker_same (o.origin.records j)
  obtain ⟨path,pins⟩ := Searching.marker_step here o guard read flag
  have go : markerTarget (marker (byteView initial.mem) l j.val) = 17 := by
    simp [markerTarget,markerJump]; exact cond
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins,w.2⟩

theorem choose_rule (o : Start l i a code initial)
    (w : Inv l i a code initial (.inspect j.val) s) (guard : Guard initial s)
    (read : True) (cond : vacant l (byteView initial.mem) = some j.val) :
    Total (Step c) (Audit auth c) (.body (.test j.val)) s (Inv l i a code initial (.free j)) := by
  have here := w.1
  change Searching l a code initial j.val (sitePC initial.rip (loopSite j.val)) s at here
  rw [loopSite,if_neg (by omega)] at here
  have flag : marker (byteView s.mem) l j.val = marker (byteView initial.mem) l j.val := by
    rw [w.2]
    exact marker_same (o.origin.records j)
  obtain ⟨path,pins⟩ := Searching.marker_step here o guard read flag
  have go : markerTarget (marker (byteView initial.mem) l j.val) = 22 := by
    rw [(first_free cond).2.1]; rfl
  rw [go] at pins
  exact local_step path ⟨(save_stable o.space o.boot_save).actions.valid,fun _ _ => rfl⟩
    ⟨pins.toPinned,cond,w.2⟩


end Discv5.RequestStart.X86_64
