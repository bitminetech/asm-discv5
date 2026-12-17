import ImportedProofs.Discv5LookupAdvance.RISCV64Choosing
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

theorem hold_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.delayed j progress) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .defer) s (Inv p base l i peers d code initial (.next j progress.defer)) := by
  obtain ⟨path,ct,same⟩ := hold o w.1 guard
  refine local_step path (equal_queue o.space.valid same) ⟨ct,?_⟩
  rw [same]
  exact w.2.defer

theorem forward_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.next j progress) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .advance) s (Inv p base l i peers d code initial (.query (j.val+1) progress)) := by
  obtain ⟨path,ct,same⟩ := forward o w.1 guard
  refine local_step path (equal_queue o.space.valid same) ⟨ct,?_⟩
  rw [same]
  exact w.2

theorem pack_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.pack j progress cand) s) (guard : Guard p base initial s) :
    Total (Step c) (Audit c) (.body .prepare) s (Inv p base l i peers d code initial (.request j progress cand)) := by
  obtain ⟨path,ct,packed,same⟩ := load_parameters o w.1 w.2.1 guard
  refine local_step path (equal_queue o.space.valid same) ⟨ct,packed,w.2.2.1,w.2.2.2.1,?_⟩
  rw [same]
  exact w.2.2.2.2

theorem settle_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.result j progress cand) s) (guard : Guard p base initial s)
    (access : progress.free.isEmpty = false →
      MarkAccess p base initial l i code j (request_startResultState base (returned l progress.free) s)) :
    Total (Step c) (Audit c) (.body (.result j.val (!progress.free.isEmpty))) s (Inv p base l i peers d code initial (.next j (progress.issued i j.val cand))) := by
  obtain ⟨t,path,ct,data,keep⟩ := settle o w.1 w.2.1 w.2.2 guard access
  apply local_step (t := t) _ keep ⟨ct,data⟩
  rw [localTrace,slot_val]
  exact path

end Discv5.LookupAdvance.RISCV64
