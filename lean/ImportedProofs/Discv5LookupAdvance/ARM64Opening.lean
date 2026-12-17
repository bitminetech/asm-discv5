import ImportedProofs.Discv5LookupAdvance.ARM64Audit
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver l i peers d code initial}

theorem idle_rule (o : Start l i peers d code initial) (off : i.active = 0) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv l i peers d code initial .leave) := by
  have head := o.head
  rw [off,activeNext] at head
  exact local_step o.path ((o.boot_save.same o.space).queue o.space.valid) ⟨head,o.idle off⟩

theorem enter_rule (o : Start l i peers d code initial) (live : i.active ≠ 0) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv l i peers d code initial .active) := by
  have head := o.head
  have nz : i.active ≠ 0#64 := live
  simp [activeNext,nz] at head
  exact local_step o.path ((o.boot_save.same o.space).queue o.space.valid) ⟨head,o.boot_save,live⟩

theorem index_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial .active s) (guard : Guard initial s)
    (grant : s.mem.canRead (l.scratch.base+8#64) 8 = true) :
    Total (Step c) (Audit c) (.body .index) s (Inv l i peers d code initial (.count 0 0)) := by
  obtain ⟨path,ct,save⟩ := index_begin o w.1 guard w.2.1 grant
  exact local_step path (index_queue o.space w.2.1 save) ⟨ct,Round.start o.state (o.live w.2.2) save⟩

theorem count_rule {acc : Nat} (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.count j.val acc) s) (guard : Guard initial s)
    (here : i.candidates[j.val]? = some cand)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true)
    (read : (probeAt initial.pc l i j s).mem.canRead ((candidateArea l i.lookup j).base+104) 8 = true) :
    Total (Step c) (Audit c) (.body (.count j.val (asked cand))) s (Inv l i peers d code initial (.count (j.val+1) (counted acc cand))) := by
  obtain ⟨t,path,ct,data,keep⟩ := count_one o here w.1 w.2 guard grant read
  apply local_step (t := t) _ (equal_queue o.space.valid keep) ⟨ct,data⟩
  rw [localTrace,slot_val]
  exact path

theorem restart_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.count i.candidates.length i.pending) s) (guard : Guard initial s)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true) :
    Total (Step c) (Audit c) (.body .restart) s (Inv l i peers d code initial (.query 0 (beginSearch i))) := by
  obtain ⟨t,path,ct,data,keep⟩ := restart o w.1 w.2 guard grant
  exact local_step path (equal_queue o.space.valid keep) ⟨ct,data⟩

end Discv5.LookupAdvance.ARM64
