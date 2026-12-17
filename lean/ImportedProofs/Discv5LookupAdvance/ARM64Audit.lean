import ImportedProofs.Discv5LookupAdvance.PublicSlot
import ImportedProofs.Discv5LookupAdvance.ARM64Stream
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

inductive Audit (c : Driver l i peers d code initial) :
    LookupAdvance.Op → State → Event → State → Prop where
  | body {s t part} (keep : KeepQueue l s.mem t.mem) :
      Audit c (.body part) s (.body (localTrace initial l i part)) t
  | distances {s u t pos ys cand}
      (called : Handoff l code s u (childPC initial.pc .lookup_distances) (sitePC initial.pc 49))
      (args : DistanceInput l i (slot pos) u)
      (here : i.candidates[pos]? = some cand)
      (left : Identified u.mem (lookupArea l i.lookup).base i.target)
      (right : Identified u.mem (candidateArea l i.lookup (slot pos)).base cand.peer.id)
      (entry : LookupDistances.ARM64.Entry u)
      (run : LookupDistances.ARM64.Completed u t ys) :
      Audit c (.distances pos) s (.distances (lookup_distancesEvents initial.pc) ys) t
  | request {s u t pos trial prior ys}
      (called : Handoff l code s u (childPC initial.pc .request_start) (sitePC initial.pc 56))
      (first : RequestStart.vacant l u.mem = trial.allocated.map Fin.val)
      (current : Current l u.mem (feed l i peers initial.mem d prior))
      (entry : RequestStart.ARM64.Boundary (c.request pos trial prior u))
      (run : RequestStart.ARM64.Execution (c.request pos trial prior u) ys t) :
      Audit c (.request pos trial prior) s (.request (request_startEvents initial.pc) ys) t
  | done {s u t ys}
      (called : Handoff l code s u (childPC initial.pc .emit_done) (sitePC initial.pc 71))
      (facts : QueueData l i u)
      (entry : EmitDone.ARM64.Entry i.capacity u)
      (run : EmitDone.ARM64.Completed u t ys)
      (publication : Publication l i code u.mem t.mem) :
      Audit c .done s (.done (emit_doneEvents initial.pc (lookupArea l i.lookup).base) ys) t

variable {c : Driver l i peers d code initial}

theorem local_step {part : Local} {post : State → Prop}
    (path : Replay initial.pc (continuation initial) s (localTrace initial l i part) t)
    (keep : KeepQueue l s.mem t.mem) (done : post t) :
    Total (Step c) (Audit c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body keep) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.LookupAdvance.ARM64
