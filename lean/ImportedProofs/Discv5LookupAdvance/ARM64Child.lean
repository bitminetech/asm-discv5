import ImportedProofs.Discv5LookupAdvance.ARM64Trace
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

open EmitDone.ARM64 in
def PublicationGrants (s t : State) (trace : EmitDone.ARM64.Transcript) : Prop :=
    (∀ e ∈ trace.body, BodyGranted s e) ∧
    (∀ e ∈ trace.action.body, s.mem.canExec e.pc 4 = true ∧ span (actionCode s) e.pc 4 ∧
      (∀ a w, e.read = some (a,w) → span (actionStack s) a w ∨
        span (Discv5.Action.ARM64.scratchLoan s) a w ∨ span (Discv5.Action.ARM64.loan s) a w) ∧
      (∀ a w, e.write = some (a,w) → s.mem.canWrite a w = true ∧
        (span (actionStack s) a w ∨ span (Discv5.Action.ARM64.loan s) a w))) ∧
    (∀ e ∈ trace.action.child, s.mem.canExec e.pc 4 = true ∧ span (zeroCode s) e.pc 4 ∧
      ∀ a w, e.write = some (a,w) → s.mem.canWrite a w = true ∧ span (Discv5.Action.ARM64.loan s) a w) ∧
    (∀ e ∈ trace.copy, span (copyCode s) e.pc 4 ∧ s.mem.canExec e.pc 4 = true ∧
      (∀ a w, e.read = some (a,w) → span (input s) a w ∧ s.mem.canRead a w = true) ∧
      (∀ a w, e.write = some (a,w) → span (actionBytes s) a w ∧ s.mem.canWrite a w = true)) ∧
    (∀ a, t.mem.perm a = s.mem.perm a)

inductive ChildSafety (c : Driver l i peers d code initial) :
    LookupAdvance.Op → State → Event → State → Prop where
  | body {s t part} (keep : KeepQueue l s.mem t.mem) :
      ChildSafety c (.body part) s (.body (localTrace initial l i part)) t
  | distances {s u t pos ys cand}
      (called : Handoff l code s u (childPC initial.pc .lookup_distances) (sitePC initial.pc 49))
      (args : DistanceInput l i (slot pos) u)
      (here : i.candidates[pos]? = some cand)
      (left : Identified u.mem (lookupArea l i.lookup).base i.target)
      (right : Identified u.mem (candidateArea l i.lookup (slot pos)).base cand.peer.id)
      (entry : LookupDistances.ARM64.Entry u)
      (run : LookupDistances.ARM64.Completed u t ys)
      (grants : ∀ e ∈ ys, LookupDistances.ARM64.Granted u e) :
      ChildSafety c (.distances pos) s (.distances (lookup_distancesEvents initial.pc) ys) t
  | request {s u t pos trial prior ys}
      (called : Handoff l code s u (childPC initial.pc .request_start) (sitePC initial.pc 56))
      (first : RequestStart.vacant l u.mem = trial.allocated.map Fin.val)
      (current : Current l u.mem (feed l i peers initial.mem d prior))
      (entry : RequestStart.ARM64.Boundary (c.request pos trial prior u))
      (run : RequestStart.ARM64.Execution (c.request pos trial prior u) ys t)
      (safe : RequestStart.ARM64.Protected (c.request pos trial prior u) ys t)
      (exclusive : RequestStart.ARM64.RaceFree (c.request pos trial prior u) ys t)
      (effects : RequestStart.ARM64.Settlement (c.request pos trial prior u) ys t) :
      ChildSafety c (.request pos trial prior) s (.request (request_startEvents initial.pc) ys) t
  | done {s u t ys}
      (called : Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 71))
      (facts : QueueData l i u)
      (entry : EmitDone.ARM64.Entry i.capacity u)
      (run : EmitDone.ARM64.Completed u t ys)
      (publication : Publication l i code u.mem t.mem)
      (grants : PublicationGrants u t ys) :
      ChildSafety c .done s (.done (emit_doneEvents initial.pc (lookupArea l i.lookup).base) ys) t

theorem children {op event} (one : Audit c op s event t) :
    ChildSafety c op s event t := by
  cases one with
  | body keep => exact .body keep
  | @distances _ u _ _ ys _ call arg here left right entry run =>
    have safe := ARM64.discv5_lookup_distances.equal.memorySafety u t ys entry run
    exact .distances call arg here left right entry run safe.1
  | @request _ u _ pos trial prior ys call first current entry run =>
    have race := ARM64.discv5_request_start.equal.concurrency
      l _ _ (loan l code) u (c.request pos trial prior u) entry ys t run
    have effects := ARM64.discv5_request_start.equal.effects
      l _ _ (loan l code) u (c.request pos trial prior u) entry ys t run
    exact .request call first current entry run race.protectedOps race effects
  | @done _ u _ ys call facts entry run pub =>
    have safe := ARM64.discv5_emit_done.equal.memorySafety i.capacity u t ys entry run
    exact .done call facts entry run pub safe

end Discv5.LookupAdvance.ARM64
