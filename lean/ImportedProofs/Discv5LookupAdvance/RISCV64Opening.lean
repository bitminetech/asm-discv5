import ImportedProofs.Discv5LookupAdvance.RISCV64Audit
noncomputable section

namespace Discv5.LookupAdvance.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

variable {c : Driver p base l i peers d code initial}

theorem idle_rule (o : Start p base l i peers d code initial) (off : i.active = 0) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv p base l i peers d code initial .leave) := by
  have head := o.head
  rw [off,activeNext] at head
  exact local_step o.path ((o.boot_save.same o.space).queue o.space.valid) ⟨head,o.idle off⟩

theorem enter_rule (o : Start p base l i peers d code initial) (live : i.active ≠ 0) :
    Total (Step c) (Audit c) (.body .enter) initial (Inv p base l i peers d code initial .active) := by
  have head := o.head
  have nz : i.active ≠ 0#64 := live
  simp [activeNext,nz] at head
  exact local_step o.path ((o.boot_save.same o.space).queue o.space.valid) ⟨head,o.boot_save,live⟩

theorem index_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial .active s) (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 18)) (l.scratch.base+8#64)) :
    Total (Step c) (Audit c) (.body .index) s (Inv p base l i peers d code initial (.count 0 0)) := by
  obtain ⟨path,ct,save⟩ := index_begin o w.1 guard w.2.1 grant
  exact local_step path (index_queue o.space w.2.1 save) ⟨ct,Round.start o.state (o.live w.2.2) save⟩

theorem count_rule {acc : Nat} (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.count j.val acc) s) (guard : Guard p base initial s)
    (here : i.candidates[j.val]? = some cand)
    (grant : WordRead p (put s .nextPC (fallPC base 27)) ((lookupArea l i.lookup).base+48))
    (read : WordRead p (put (probeAt base l i j s) .nextPC (fallPC base 33)) ((candidateArea l i.lookup j).base+104)) :
    Total (Step c) (Audit c) (.body (.count j.val (asked cand))) s (Inv p base l i peers d code initial (.count (j.val+1) (counted acc cand))) := by
  obtain ⟨t,path,ct,data,keep⟩ := count_one o here w.1 w.2 guard grant read
  apply local_step (t := t) _ (equal_queue o.space.valid keep) ⟨ct,data⟩
  rw [localTrace,slot_val]
  exact path

theorem restart_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.count i.candidates.length i.pending) s) (guard : Guard p base initial s)
    (grant : WordRead p (put s .nextPC (fallPC base 27)) ((lookupArea l i.lookup).base+48)) :
    Total (Step c) (Audit c) (.body .restart) s (Inv p base l i peers d code initial (.query 0 (beginSearch i))) := by
  obtain ⟨t,path,ct,data,keep⟩ := restart o w.1 w.2 guard grant
  exact local_step path (equal_queue o.space.valid keep) ⟨ct,data⟩

end Discv5.LookupAdvance.RISCV64
