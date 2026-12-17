import ImportedProofs.Discv5LookupStart.RISCV64Ending
noncomputable section

namespace Discv5.LookupStart.RISCV64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver p base l i book d code initial}

theorem done_rule (o : Start p base l i book d code initial) (fullTable : vacant i = none)
    (w : Inv p base l i book d code initial (.search 4) s) (guard : Guard p base initial s)
    (host : DoneMapping p (emit_doneCall s base l.scratch.base (source initial)) (childPC base .emit_done) code) :
    Total (Step c) (Audit c) .done s (Inv p base l i book d code initial .finish) := by
  obtain ⟨parent,_,stable⟩ := w
  obtain ⟨path,called,arg⟩ := approach_emit o parent.toPinned guard
  have ready := full_ready o parent.toPinned called stable
  have facts := queue_data arg ready
  have entry := done_entry o called arg facts ready host
  obtain ⟨t,ys,run,_⟩ := RISCV64.discv5_emit_done.equal.termination _ _ _ _ entry
  refine ⟨⟨_,t,.done path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | done alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    obtain ⟨ret,out,_⟩ := done_post o parent.toPinned called ready stable fullTable facts entry child
    exact ⟨.done called arg facts entry child,ret,out⟩
end Discv5.LookupStart.RISCV64
