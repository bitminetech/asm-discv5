import ImportedProofs.Discv5LookupAdvance.RISCV64Disclose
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

structure Links : Prop where
  distance : Equal LookupDistances.RISCV64.requirements
  request : Equal RequestStart.RISCV64.requirements
  done : Equal EmitDone.RISCV64.requirements
  targets : ∀ k ∈ sites, callSiteMatches k = true

theorem links : Links :=
  ⟨RISCV64.discv5_lookup_distances.equal,RISCV64.discv5_request_start.equal,
    RISCV64.discv5_emit_done.equal,fun _ h => every_call_site_exact h⟩

structure Settlement (c : Driver p base l i peers d code initial) (es : List Event) (v : Machine) : Prop where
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
  finalState : Outcome l i peers d code (ramView p initial) (ramView p v) (reference i)

theorem settled (g : Boundary c) {es} (run : Execution c es t) :
    Settlement c es t := by
  have count := limits i.pending i.free.length i.fresh
  exact ⟨(protection g run).calls,route_order i,count.1,count.2.1,
    (scan_order _ _ _).2,finish_iff _ _ _,completion_fits i,completion_short i,
    (g.env.complete.2 _ _ run).2.2.1⟩

end Discv5.LookupAdvance.RISCV64
