import ImportedProofs.Discv5LookupAdvance.RISCV64Opening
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

theorem skip_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.query j.val progress) s) (guard : Guard p base initial s)
    (here : i.candidates[j.val]? = some cand) (fresh : eligible cand = false)
    (grant : WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48))
    (read : WordRead p (put (seekAt base l i j s) .nextPC (fallPC base 47)) ((candidateArea l i.lookup j).base+104)) :
    Total (Step c) (Audit c) (.body (.inspect j.val false)) s (Inv p base l i peers d code initial (.next j progress)) := by
  obtain ⟨t,path,ct,data,keep⟩ := inspect o here w.1 w.2 guard grant read
  rw [fresh] at path ct
  apply local_step (t := t) _ (equal_queue o.space.valid keep) ⟨ct.toSearching,data.skip⟩
  rw [localTrace,slot_val]
  exact path

theorem limit_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.query j.val progress) s) (guard : Guard p base initial s)
    (here : i.candidates[j.val]? = some cand) (fresh : eligible cand = true)
    (cap : 3 ≤ progress.pending) (fit : progress.Fits j.val)
    (grant : WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48))
    (read : WordRead p (put (seekAt base l i j s) .nextPC (fallPC base 47)) ((candidateArea l i.lookup j).base+104)) :
    Total (Step c) (Audit c) (.body (.inspect j.val true)) s (Inv p base l i peers d code initial (.delayed j progress)) := by
  obtain ⟨t,path,ct,data,keep⟩ := inspect o here w.1 w.2 guard grant read
  rw [fresh] at path ct
  rw [if_pos rfl,limit_choice fit.1,if_pos cap] at ct
  apply local_step (t := t) _ (equal_queue o.space.valid keep) ⟨ct.toSearching,data⟩
  rw [localTrace,slot_val]
  exact path

theorem select_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.query j.val progress) s) (guard : Guard p base initial s)
    (here : i.candidates[j.val]? = some cand) (fresh : eligible cand = true)
    (cap : progress.pending < 3)
    (grant : WordRead p (put s .nextPC (fallPC base 41)) ((lookupArea l i.lookup).base+48))
    (read : WordRead p (put (seekAt base l i j s) .nextPC (fallPC base 47)) ((candidateArea l i.lookup j).base+104)) :
    Total (Step c) (Audit c) (.body (.inspect j.val true)) s (Inv p base l i peers d code initial (.distance j progress cand)) := by
  obtain ⟨t,path,ct,data,keep⟩ := inspect o here w.1 w.2 guard grant read
  rw [fresh] at path ct
  rw [if_pos rfl,limit_choice (show progress.pending ≤ 16 by omega),if_neg (Nat.not_le_of_gt cap)] at ct
  apply local_step (t := t) _ (equal_queue o.space.valid keep) ⟨ct,here,fresh,data⟩
  rw [localTrace,slot_val]
  exact path

end Discv5.LookupAdvance.RISCV64
