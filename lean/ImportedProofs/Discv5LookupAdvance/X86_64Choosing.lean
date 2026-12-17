import ImportedProofs.Discv5LookupAdvance.X86_64Opening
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

theorem skip_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.query j.val progress) s) (guard : Guard initial s)
    (here : i.candidates[j.val]? = some cand) (fresh : eligible cand = false) :
    Total (Step c) (Audit auth c) (.body (.inspect j.val false)) s (Inv l i peers d code initial (.next j progress)) := by
  obtain ⟨t,path,ct,data,keep⟩ := inspect o here w.1 w.2 guard
  rw [fresh] at path ct
  apply local_step (t := t) _ (equal_queue o.space.valid keep) ⟨ct.toSearching,data.skip⟩
  rw [localTrace,slot_val]
  exact path

theorem limit_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.query j.val progress) s) (guard : Guard initial s)
    (here : i.candidates[j.val]? = some cand) (fresh : eligible cand = true)
    (cap : 3 ≤ progress.pending) (fit : progress.Fits j.val) :
    Total (Step c) (Audit auth c) (.body (.inspect j.val true)) s (Inv l i peers d code initial (.delayed j progress)) := by
  obtain ⟨t,path,ct,data,keep⟩ := inspect o here w.1 w.2 guard
  rw [fresh] at path ct
  rw [if_pos rfl,limit_choice fit.1,if_pos cap] at ct
  apply local_step (t := t) _ (equal_queue o.space.valid keep) ⟨ct.toSearching,data⟩
  rw [localTrace,slot_val]
  exact path

theorem select_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.query j.val progress) s) (guard : Guard initial s)
    (here : i.candidates[j.val]? = some cand) (fresh : eligible cand = true)
    (cap : progress.pending < 3) :
    Total (Step c) (Audit auth c) (.body (.inspect j.val true)) s (Inv l i peers d code initial (.distance j progress cand)) := by
  obtain ⟨t,path,ct,data,keep⟩ := inspect o here w.1 w.2 guard
  rw [fresh] at path ct
  rw [if_pos rfl,limit_choice (show progress.pending ≤ 16 by omega),if_neg (Nat.not_le_of_gt cap)] at ct
  apply local_step (t := t) _ (equal_queue o.space.valid keep) ⟨ct,here,fresh,data⟩
  rw [localTrace,slot_val]
  exact path

end Discv5.LookupAdvance.X86_64
