import ImportedProofs.Discv5LookupAdvance.X86_64Trace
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

open EmitDone.X86_64 in
def PublicationGrants (g : EmitDone.X86_64.Grants) (s _t : Cpu) (trace : EmitDone.X86_64.Transcript) : Prop :=
    (∀ e ∈ trace.body, BodyGranted g s e) ∧ (∀ e ∈ trace.action.body, NestedActionGranted g s e) ∧
    (∀ e ∈ trace.action.child, NestedZeroGranted g s e) ∧ (∀ e ∈ trace.copy, NestedCopyGranted g s e)

inductive ChildSafety (auth : MsgFinish.X86_64.Authority) (c : Driver l i peers d code initial) :
    LookupAdvance.Op → Cpu → Event → Cpu → Prop where
  | body {s t part} (keep : KeepQueue l (byteView s.mem) (byteView t.mem)) :
      ChildSafety auth c (.body part) s (.body (localTrace initial l i part)) t
  | distances {s u t pos ys cand}
      (called : Handoff l code s u (childPC initial.rip .lookup_distances) (sitePC initial.rip 43))
      (args : DistanceInput l i (slot pos) u)
      (here : i.candidates[pos]? = some cand)
      (left : Identified (byteView u.mem) (lookupArea l i.lookup).base i.target)
      (right : Identified (byteView u.mem) (candidateArea l i.lookup (slot pos)).base cand.peer.id)
      (entry : LookupDistances.X86_64.Entry (distanceGrant auth) u)
      (run : LookupDistances.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, LookupDistances.X86_64.Granted (distanceGrant auth) u e) :
      ChildSafety auth c (.distances pos) s (.distances (lookup_distancesEvents initial.rip (outer l).base) ys) t
  | request {s u t pos trial prior ys}
      (called : Handoff l code s u (childPC initial.rip .request_start) (sitePC initial.rip 51))
      (first : RequestStart.vacant l (byteView u.mem) = trial.allocated.map Fin.val)
      (current : Current l (byteView u.mem) (feed l i peers (byteView initial.mem) d prior))
      (entry : RequestStart.X86_64.Boundary auth (c.request pos trial prior u))
      (run : RequestStart.X86_64.Execution (c.request pos trial prior u) ys t)
      (safe : RequestStart.X86_64.Protected auth (c.request pos trial prior u) ys t)
      (exclusive : RequestStart.X86_64.RaceFree auth (c.request pos trial prior u) ys t)
      (effects : RequestStart.X86_64.Settlement auth (c.request pos trial prior u) ys t) :
      ChildSafety auth c (.request pos trial prior) s (.request (request_startEvents initial.rip (outer l).base) ys) t
  | done {s u t ys}
      (called : Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 67))
      (facts : QueueData l i u)
      (entry : EmitDone.X86_64.Entry (doneGrant auth) i.capacity u)
      (run : EmitDone.X86_64.Completed u t ys)
      (publication : Publication l i code (byteView u.mem) (byteView t.mem))
      (grants : PublicationGrants (doneGrant auth) u t ys) :
      ChildSafety auth c .done s (.done (emit_doneEvents initial.rip (outer l).base (lookupArea l i.lookup).base) ys) t

theorem children {op event} (one : Audit auth c op s event t) :
    ChildSafety auth c op s event t := by
  cases one with
  | body keep => exact .body keep
  | @distances _ u _ _ ys _ call arg here left right entry run =>
    have safe := X86_64.discv5_lookup_distances.equal.memorySafety (distanceGrant auth) u t ys entry run
    exact .distances call arg here left right entry run safe.1
  | @request _ u _ pos trial prior ys call first current entry run =>
    have race := X86_64.discv5_request_start.equal.concurrency
      l _ _ (loan l code) u auth (c.request pos trial prior u) entry ys t run
    have effects := X86_64.discv5_request_start.equal.effects
      l _ _ (loan l code) u auth (c.request pos trial prior u) entry ys t run
    exact .request call first current entry run race.protectedOps race effects
  | @done _ u _ ys call facts entry run pub =>
    have safe := X86_64.discv5_emit_done.equal.memorySafety (doneGrant auth) i.capacity u t ys entry run
    exact .done call facts entry run pub safe

end Discv5.LookupAdvance.X86_64
