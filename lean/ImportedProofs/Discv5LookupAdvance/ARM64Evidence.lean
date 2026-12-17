import ImportedProofs.Discv5LookupAdvance.ARM64Disclose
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

structure Links : Prop where
  distance : Equal LookupDistances.ARM64.requirements
  request : Equal RequestStart.ARM64.requirements
  done : Equal EmitDone.ARM64.requirements
  targets : ∀ k : Site, linkedCall k = true

theorem links : Links :=
  ⟨ARM64.discv5_lookup_distances.equal,ARM64.discv5_request_start.equal,
    ARM64.discv5_emit_done.equal,every_call_linked⟩

structure Settlement (c : Driver l i peers d code initial) (es : List Event) (v : State) : Prop where
  trace : Chain (ChildSafety c) (route i) initial es v
  order : (route i).filterMap requestOf = if i.active = 0 then [] else attempts i
  pending : (scan i.pending i.free.length i.fresh).outstanding ≤ max i.pending 3
  capacity : (scan i.pending i.free.length i.fresh).accepted.length ≤ i.free.length
  nearest : (scan i.pending i.free.length i.fresh).accepted = selected i.pending i.free.length i.fresh
  exhausted : ((scan i.pending i.free.length i.fresh).outstanding = 0 ∧
    (scan i.pending i.free.length i.fresh).deferred = 0) ↔ i.pending = 0 ∧ i.fresh = []
  fits : 24 + i.used + 56 ≤ i.capacity →
    ∃ r, completion i = some r ∧ r.reservation.usedAfter = i.used+56
  short : i.capacity < 24 + i.used + 56 → completion i = none
  finalState : Outcome l i peers d code initial.mem v.mem (reference i)

theorem settled (g : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t := by
  have count := limits i.pending i.free.length i.fresh
  exact ⟨(protection g run).calls,route_order i,count.1,count.2.1,
    (scan_order _ _ _).2,finish_iff _ _ _,completion_fits i,completion_short i,
    (g.env.complete.2 _ _ run).2.2.1⟩

end Discv5.LookupAdvance.ARM64
