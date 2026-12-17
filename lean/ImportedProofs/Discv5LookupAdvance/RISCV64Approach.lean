import ImportedProofs.Discv5LookupAdvance.RISCV64Handoff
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

theorem dist_approach (o : Start p base l i peers d code initial) (h : Focus p base l i code initial j progress (sitePC base 51) s)
    (guard : Guard p base initial s) :
    BodyReplay base (link initial) s (lookup_distancesEvents base) (lookup_distancesCall s base (lookupArea l i.lookup).base (candidateArea l i.lookup j).base) := by
  exact (lookup_distances_call guard h.pc h.lookup h.atNode (o.aligned .lookup_distances)).1

theorem request_approach (o : Start p base l i peers d code initial) (h : Focus p base l i code initial j progress (sitePC base 58) s)
    (guard : Guard p base initial s) :
    BodyReplay base (link initial) s (request_startEvents base) (request_startCall s base l.scratch.base (candidateArea l i.lookup j).base) := by
  exact (request_start_call guard h.pc h.work h.atNode (o.aligned .request_start)).1

theorem emit_approach (o : Start p base l i peers d code initial) (h : Pinned p base l i code initial (sitePC base 72) s)
    (guard : Guard p base initial s)
    (data : Emitting l i d code (ramView p initial) (ramView p s))
    (grant : ∀ u, Kept s u → u.mem = s.mem →
      WordRead p (put u .nextPC (fallPC base 74)) ((lookupArea l i.lookup).base+40)) :
    BodyReplay base (link initial) s (emit_doneEvents base (lookupArea l i.lookup).base) (emit_doneCall s base l.scratch.base (lookupArea l i.lookup).base i.found) := by
  have word : mappedBytes (view p s) ((lookupArea l i.lookup).base+40#64) 8 = i.found := by
    rw [← view_word]
    exact data.ready.found
  exact (emit_done_call guard h.pc h.work h.lookup grant word (o.aligned .emit_done)).1

end Discv5.LookupAdvance.RISCV64
