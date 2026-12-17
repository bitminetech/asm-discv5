import ImportedProofs.Discv5LookupAdvance.X86_64Audit
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l i peers d code initial}

theorem idle_rule (o : Start l i peers d code initial) (off : i.active = 0) :
    Total (Step c) (Audit auth c) (.body .enter) initial (Inv l i peers d code initial .leave) := by
  have head := o.head
  rw [off,activeNext] at head
  exact local_step o.path ((o.boot_save.same o.space).queue o.space.valid) ⟨head,o.idle off⟩

theorem enter_rule (o : Start l i peers d code initial) (live : i.active ≠ 0) :
    Total (Step c) (Audit auth c) (.body .enter) initial (Inv l i peers d code initial .active) := by
  have head := o.head
  have nz : i.active ≠ 0#64 := live
  simp [activeNext,nz] at head
  exact local_step o.path ((o.boot_save.same o.space).queue o.space.valid) ⟨head,o.boot_save,live⟩

theorem index_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial .active s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .index) s (Inv l i peers d code initial (.count 0 0)) := by
  obtain ⟨path,ct,save⟩ := index_begin o w.1 guard w.2.1
  exact local_step path (index_queue o.space w.2.1 save) ⟨ct,Round.start o.state (o.live w.2.2) save⟩

theorem count_rule {acc : Nat} (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.count j.val acc) s) (guard : Guard initial s)
    (here : i.candidates[j.val]? = some cand) :
    Total (Step c) (Audit auth c) (.body (.count j.val (asked cand))) s (Inv l i peers d code initial (.count (j.val+1) (counted acc cand))) := by
  obtain ⟨t,path,ct,data,keep⟩ := count_one o here w.1 w.2 guard
  apply local_step (t := t) _ (equal_queue o.space.valid keep) ⟨ct,data⟩
  rw [localTrace,slot_val]
  exact path

theorem restart_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.count i.candidates.length i.pending) s) (guard : Guard initial s) :
    Total (Step c) (Audit auth c) (.body .restart) s (Inv l i peers d code initial (.query 0 (beginSearch i))) := by
  obtain ⟨t,path,ct,data,keep⟩ := restart o w.1 w.2 guard
  exact local_step path (equal_queue o.space.valid keep) ⟨ct,data⟩

end Discv5.LookupAdvance.X86_64
