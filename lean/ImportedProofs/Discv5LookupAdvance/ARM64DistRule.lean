import ImportedProofs.Discv5LookupAdvance.ARM64Ending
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

theorem distance_rule (o : Start l i peers d code initial)
    (w : Inv l i peers d code initial (.distance j progress cand) s) (guard : Guard initial s)
    (host : DistanceMapping (lookup_distancesCall initial.pc s) code) :
    Total (Step c) (Audit c) (.distances j.val) s (Inv l i peers d code initial (.pack j progress cand)) := by
  obtain ⟨parent,here,fresh,prior⟩ := w
  have path := dist_approach o parent guard
  let u := lookup_distancesCall initial.pc s
  obtain ⟨call,regs⟩ := dist_handoff o parent
  have data := prior.keep call.setup
  have entry := distance_entry o call regs host
  obtain ⟨t,ys,run,_⟩ := ARM64.discv5_lookup_distances.equal.termination u entry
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

end Discv5.LookupAdvance.ARM64
