import ImportedProofs.Discv5LookupAdvance.RISCV64Ending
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

theorem distance_rule (o : Start p base l i peers d code initial)
    (w : Inv p base l i peers d code initial (.distance j progress cand) s) (guard : Guard p base initial s)
    (host : DistanceMapping p (lookup_distancesCall s base (lookupArea l i.lookup).base (candidateArea l i.lookup j).base) (childPC base .lookup_distances) code) :
    Total (Step c) (Audit c) (.distances j.val) s (Inv p base l i peers d code initial (.pack j progress cand)) := by
  obtain ⟨parent,here,fresh,prior⟩ := w
  have path := dist_approach o parent guard
  let u := lookup_distancesCall s base (lookupArea l i.lookup).base (candidateArea l i.lookup j).base
  obtain ⟨call,regs⟩ := dist_handoff o parent
  have data := prior.keep call.setup
  have entry := distance_entry o call regs host
  obtain ⟨t,ys,run,_⟩ := RISCV64.discv5_lookup_distances.equal.termination p u (childPC base .lookup_distances) entry
  refine ⟨⟨_,t,.distances path rfl run⟩,?_⟩
  intro event t' other
  cases other with
  | distances alt length child =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    have result := distance_output regs entry child here data
    have tmp := distance_frame o call entry child
    have ret := distance_return entry child
    have pass := call.resume o.space ret (tmp.text o.space)
    refine ⟨.distances call ?_ here data.table.header.target ?_ entry child,
      pass.focus o parent,result,here,fresh,data.keep tmp⟩
    · rw [slot_val]; exact regs
    · rw [slot_val]; exact (data.table.peer j cand here).id

end Discv5.LookupAdvance.RISCV64
