import ImportedProofs.Discv5LookupAdvance.ARM64Choosing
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

theorem hold_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.delayed j progress) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .defer) s (Inv l i peers d code initial (.next j progress.defer)) := by
  obtain ⟨path,ct,same⟩ := hold o w.1 guard
  refine local_step path (equal_queue o.space.valid same) ⟨ct,?_⟩
  rw [same]
  exact w.2.defer

theorem forward_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.next j progress) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .advance) s (Inv l i peers d code initial (.query (j.val+1) progress)) := by
  obtain ⟨path,ct,same⟩ := forward o w.1 guard
  refine local_step path (equal_queue o.space.valid same) ⟨ct,?_⟩
  rw [same]
  exact w.2

theorem pack_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.pack j progress cand) s) (guard : Guard initial s) :
    Total (Step c) (Audit c) (.body .prepare) s (Inv l i peers d code initial (.request j progress cand)) := by
  obtain ⟨path,ct,packed,same⟩ := load_parameters o w.1 w.2.1 guard
  refine local_step path (equal_queue o.space.valid same) ⟨ct,packed,w.2.2.1,w.2.2.2.1,?_⟩
  rw [same]
  exact w.2.2.2.2

theorem settle_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.result j progress cand) s) (guard : Guard initial s)
    (access : progress.free.isEmpty = false →
      MarkAccess initial l i j (request_startResultState initial.pc (returned l progress.free) s)) :
    Total (Step c) (Audit c) (.body (.result j.val (!progress.free.isEmpty))) s (Inv l i peers d code initial (.next j (progress.issued i j.val cand))) := by
  obtain ⟨t,path,ct,data,keep⟩ := settle o w.1 w.2.1 w.2.2 guard access
  apply local_step (t := t) _ keep ⟨ct,data⟩
  rw [localTrace,slot_val]
  exact path

end Discv5.LookupAdvance.ARM64
