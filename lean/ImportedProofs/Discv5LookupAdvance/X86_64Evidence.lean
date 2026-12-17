import ImportedProofs.Discv5LookupAdvance.X86_64Disclose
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

structure Links : Prop where
  distance : Equal LookupDistances.X86_64.requirements
  request : Equal RequestStart.X86_64.requirements
  done : Equal EmitDone.X86_64.requirements
  targets : ∀ k : Site, callSiteMatches k = true

theorem links : Links :=
  ⟨X86_64.discv5_lookup_distances.equal,X86_64.discv5_request_start.equal,
    X86_64.discv5_emit_done.equal,every_call_site_exact⟩

structure Settlement (auth : MsgFinish.X86_64.Authority) (c : Driver l i peers d code initial) (es : List Event) (v : Cpu) : Prop where
  trace : Chain (ChildSafety auth c) (route i) initial es v
  order : (route i).filterMap requestOf = if i.active = 0 then [] else attempts i
  pending : (scan i.pending i.free.length i.fresh).outstanding ≤ max i.pending 3
  capacity : (scan i.pending i.free.length i.fresh).accepted.length ≤ i.free.length
  nearest : (scan i.pending i.free.length i.fresh).accepted = selected i.pending i.free.length i.fresh
  exhausted : ((scan i.pending i.free.length i.fresh).outstanding = 0 ∧
    (scan i.pending i.free.length i.fresh).deferred = 0) ↔ i.pending = 0 ∧ i.fresh = []
  fits : 24 + i.used + 56 ≤ i.capacity →
    ∃ r, completion i = some r ∧ r.reservation.usedAfter = i.used+56
  short : i.capacity < 24 + i.used + 56 → completion i = none
  finalState : Outcome l i peers d code (byteView initial.mem) (byteView v.mem) (reference i)

theorem settled (g : Boundary auth c) {es} (run : Execution c es t) :
    Settlement auth c es t := by
  have count := limits i.pending i.free.length i.fresh
  exact ⟨(protection g run).calls,route_order i,count.1,count.2.1,
    (scan_order _ _ _).2,finish_iff _ _ _,completion_fits i,completion_short i,
    (g.env.complete.2 _ _ run).2.2.1⟩

end Discv5.LookupAdvance.X86_64
