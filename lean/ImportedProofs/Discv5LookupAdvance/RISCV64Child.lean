import ImportedProofs.Discv5LookupAdvance.RISCV64Trace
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

inductive ChildSafety (c : Driver p base l i peers d code initial) :
    LookupAdvance.Op → Machine → Event → Machine → Prop where
  | body {s t part} (keep : KeepQueue l (ramView p s) (ramView p t)) :
      ChildSafety c (.body part) s (.body (localTrace base initial l i part)) t
  | distances {s u t pos ys cand}
      (called : Handoff p l code s u (childPC base .lookup_distances) (sitePC base 54))
      (args : DistanceInput l i (slot pos) u)
      (here : i.candidates[pos]? = some cand)
      (left : Identified (ramView p u) (lookupArea l i.lookup).base i.target)
      (right : Identified (ramView p u) (candidateArea l i.lookup (slot pos)).base cand.peer.id)
      (entry : LookupDistances.RISCV64.Entry p u (childPC base .lookup_distances))
      (run : LookupDistances.RISCV64.Completed (childPC base .lookup_distances) u t ys)
      (body : ∀ e ∈ ys.caller ++ ys.resumed, LookupDistances.RISCV64.BodyGranted p (childPC base .lookup_distances) u e)
      (child : ∀ e ∈ ys.callee, LookupDistances.RISCV64.CalleeGranted p (childPC base .lookup_distances) u e) :
      ChildSafety c (.distances pos) s (.distances (lookup_distancesEvents base) ys) t
  | request {s u t pos trial prior ys}
      (called : Handoff p l code s u (childPC base .request_start) (sitePC base 61))
      (first : RequestStart.vacant l (ramView p u) = trial.allocated.map Fin.val)
      (current : Current l (ramView p u) (feed l i peers (ramView p initial) d prior))
      (entry : RequestStart.RISCV64.Boundary (base := (childPC base .request_start)) (c.request pos trial prior u))
      (run : RequestStart.RISCV64.Execution (base := (childPC base .request_start)) (c.request pos trial prior u) ys t)
      (safe : RequestStart.RISCV64.Protected (base := (childPC base .request_start)) (c.request pos trial prior u) ys t)
      (exclusive : RequestStart.RISCV64.RaceFree (base := (childPC base .request_start)) (c.request pos trial prior u) ys t)
      (effects : RequestStart.RISCV64.Settlement (base := (childPC base .request_start)) (c.request pos trial prior u) ys t) :
      ChildSafety c (.request pos trial prior) s (.request (request_startEvents base) ys) t
  | done {s u t ys}
      (called : Handoff p l code s u (childPC base .emit_done) (sitePC base 76))
      (facts : QueueData p l i u)
      (entry : EmitDone.RISCV64.Entry p i.capacity u (childPC base .emit_done))
      (run : EmitDone.RISCV64.Completed (childPC base .emit_done) u t ys)
      (publication : Publication l i code (ramView p u) (ramView p t))
      (grants : EmitDone.RISCV64.TraceGrants p u (childPC base .emit_done) ys) :
      ChildSafety c .done s (.done (emit_doneEvents base (lookupArea l i.lookup).base) ys) t

theorem children {op event} (one : Audit c op s event t) :
    ChildSafety c op s event t := by
  cases one with
  | body keep => exact .body keep
  | @distances _ u _ _ ys _ call arg here left right entry run =>
    have safe := RISCV64.discv5_lookup_distances.equal.memorySafety p u (childPC base .lookup_distances) t ys entry run
    exact .distances call arg here left right entry run safe.1 safe.2.1
  | @request _ u _ pos trial prior ys call first current entry run =>
    have race := RISCV64.discv5_request_start.equal.concurrency
      p (childPC base .request_start) l _ _ (loan l code) u (c.request pos trial prior u) entry ys t run
    have effects := RISCV64.discv5_request_start.equal.effects
      p (childPC base .request_start) l _ _ (loan l code) u (c.request pos trial prior u) entry ys t run
    exact .request call first current entry run race.protectedOps race effects
  | @done _ u _ ys call facts entry run pub =>
    have safe := RISCV64.discv5_emit_done.equal.memorySafety p i.capacity u (childPC base .emit_done) t ys entry run
    exact .done call facts entry run pub safe.1

end Discv5.LookupAdvance.RISCV64
