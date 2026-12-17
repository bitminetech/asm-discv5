import ImportedProofs.Discv5LookupAdvance.ARM64Opening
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

theorem skip_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.query j.val progress) s) (guard : Guard initial s)
    (here : i.candidates[j.val]? = some cand) (fresh : eligible cand = false)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true)
    (read : (seekAt initial.pc l i j s).mem.canRead ((candidateArea l i.lookup j).base+104) 8 = true) :
    Total (Step c) (Audit c) (.body (.inspect j.val false)) s (Inv l i peers d code initial (.next j progress)) := by
  obtain ⟨t,path,ct,data,keep⟩ := inspect o here w.1 w.2 guard grant read
  rw [fresh] at path ct
  apply local_step (t := t) _ (equal_queue o.space.valid keep) ⟨ct.toSearching,data.skip⟩
  rw [localTrace,slot_val]
  exact path

theorem limit_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.query j.val progress) s) (guard : Guard initial s)
    (here : i.candidates[j.val]? = some cand) (fresh : eligible cand = true)
    (cap : 3 ≤ progress.pending) (fit : progress.Fits j.val)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true)
    (read : (seekAt initial.pc l i j s).mem.canRead ((candidateArea l i.lookup j).base+104) 8 = true) :
    Total (Step c) (Audit c) (.body (.inspect j.val true)) s (Inv l i peers d code initial (.delayed j progress)) := by
  obtain ⟨t,path,ct,data,keep⟩ := inspect o here w.1 w.2 guard grant read
  rw [fresh] at path ct
  rw [if_pos rfl,limit_choice fit.1,if_pos cap] at ct
  apply local_step (t := t) _ (equal_queue o.space.valid keep) ⟨ct.toSearching,data⟩
  rw [localTrace,slot_val]
  exact path

theorem select_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.query j.val progress) s) (guard : Guard initial s)
    (here : i.candidates[j.val]? = some cand) (fresh : eligible cand = true)
    (cap : progress.pending < 3)
    (grant : s.mem.canRead ((lookupArea l i.lookup).base+48) 8 = true)
    (read : (seekAt initial.pc l i j s).mem.canRead ((candidateArea l i.lookup j).base+104) 8 = true) :
    Total (Step c) (Audit c) (.body (.inspect j.val true)) s (Inv l i peers d code initial (.distance j progress cand)) := by
  obtain ⟨t,path,ct,data,keep⟩ := inspect o here w.1 w.2 guard grant read
  rw [fresh] at path ct
  rw [if_pos rfl,limit_choice (show progress.pending ≤ 16 by omega),if_neg (Nat.not_le_of_gt cap)] at ct
  apply local_step (t := t) _ (equal_queue o.space.valid keep) ⟨ct,here,fresh,data⟩
  rw [localTrace,slot_val]
  exact path

end Discv5.LookupAdvance.ARM64
