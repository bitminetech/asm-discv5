import ImportedProofs.Discv5LookupAdvance.PublicSlot
import ImportedProofs.Discv5LookupAdvance.X86_64Stream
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

def distanceGrant (a : MsgFinish.X86_64.Authority) : LookupDistances.X86_64.Authority :=
  ⟨⟨a.readable,a.executable⟩,a.writable⟩

def doneGrant (a : MsgFinish.X86_64.Authority) : EmitDone.X86_64.Grants :=
  ⟨a.executable,a.readable,a.writable⟩

inductive Audit (auth : MsgFinish.X86_64.Authority) (c : Driver l i peers d code initial) :
    LookupAdvance.Op → Cpu → Event → Cpu → Prop where
  | body {s t part} (keep : KeepQueue l (byteView s.mem) (byteView t.mem)) :
      Audit auth c (.body part) s (.body (localTrace initial l i part)) t
  | distances {s u t pos ys cand}
      (called : Handoff l code s u (childPC initial.rip .lookup_distances) (sitePC initial.rip 43))
      (args : DistanceInput l i (slot pos) u)
      (here : i.candidates[pos]? = some cand)
      (left : Identified (byteView u.mem) (lookupArea l i.lookup).base i.target)
      (right : Identified (byteView u.mem) (candidateArea l i.lookup (slot pos)).base cand.peer.id)
      (entry : LookupDistances.X86_64.Entry (distanceGrant auth) u)
      (run : LookupDistances.X86_64.Completed u t ys) :
      Audit auth c (.distances pos) s (.distances (lookup_distancesEvents initial.rip (outer l).base) ys) t
  | request {s u t pos trial prior ys}
      (called : Handoff l code s u (childPC initial.rip .request_start) (sitePC initial.rip 51))
      (first : RequestStart.vacant l (byteView u.mem) = trial.allocated.map Fin.val)
      (current : Current l (byteView u.mem) (feed l i peers (byteView initial.mem) d prior))
      (entry : RequestStart.X86_64.Boundary auth (c.request pos trial prior u))
      (run : RequestStart.X86_64.Execution (c.request pos trial prior u) ys t) :
      Audit auth c (.request pos trial prior) s (.request (request_startEvents initial.rip (outer l).base) ys) t
  | done {s u t ys}
      (called : Handoff l code s u (childPC initial.rip .emit_done) (sitePC initial.rip 67))
      (facts : QueueData l i u)
      (entry : EmitDone.X86_64.Entry (doneGrant auth) i.capacity u)
      (run : EmitDone.X86_64.Completed u t ys)
      (publication : Publication l i code (byteView u.mem) (byteView t.mem)) :
      Audit auth c .done s (.done (emit_doneEvents initial.rip (outer l).base (lookupArea l i.lookup).base) ys) t

variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l i peers d code initial}

theorem local_step {part : Local} {post : Cpu → Prop}
    (path : Replay initial.rip (continuation initial) s (localTrace initial l i part) t)
    (keep : KeepQueue l (byteView s.mem) (byteView t.mem)) (done : post t) :
    Total (Step c) (Audit auth c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body keep) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.LookupAdvance.X86_64
