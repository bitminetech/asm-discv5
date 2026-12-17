import ImportedProofs.Discv5LookupAdvance.PublicSlot
import ImportedProofs.Discv5LookupAdvance.RISCV64Stream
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

inductive Audit (c : Driver p base l i peers d code initial) :
    LookupAdvance.Op → Machine → Event → Machine → Prop where
  | body {s t part} (keep : KeepQueue l (ramView p s) (ramView p t)) :
      Audit c (.body part) s (.body (localTrace base initial l i part)) t
  | distances {s u t pos ys cand}
      (called : Handoff p l code s u (childPC base .lookup_distances) (sitePC base 54))
      (args : DistanceInput l i (slot pos) u)
      (here : i.candidates[pos]? = some cand)
      (left : Identified (ramView p u) (lookupArea l i.lookup).base i.target)
      (right : Identified (ramView p u) (candidateArea l i.lookup (slot pos)).base cand.peer.id)
      (entry : LookupDistances.RISCV64.Entry p u (childPC base .lookup_distances))
      (run : LookupDistances.RISCV64.Completed (childPC base .lookup_distances) u t ys) :
      Audit c (.distances pos) s (.distances (lookup_distancesEvents base) ys) t
  | request {s u t pos trial prior ys}
      (called : Handoff p l code s u (childPC base .request_start) (sitePC base 61))
      (first : RequestStart.vacant l (ramView p u) = trial.allocated.map Fin.val)
      (current : Current l (ramView p u) (feed l i peers (ramView p initial) d prior))
      (entry : RequestStart.RISCV64.Boundary (base := (childPC base .request_start)) (c.request pos trial prior u))
      (run : RequestStart.RISCV64.Execution (base := (childPC base .request_start)) (c.request pos trial prior u) ys t) :
      Audit c (.request pos trial prior) s (.request (request_startEvents base) ys) t
  | done {s u t ys}
      (called : Handoff p l code s u (childPC base .emit_done) (sitePC base 76))
      (facts : QueueData p l i u)
      (entry : EmitDone.RISCV64.Entry p i.capacity u (childPC base .emit_done))
      (run : EmitDone.RISCV64.Completed (childPC base .emit_done) u t ys)
      (publication : Publication l i code (ramView p u) (ramView p t)) :
      Audit c .done s (.done (emit_doneEvents base (lookupArea l i.lookup).base) ys) t

variable {c : Driver p base l i peers d code initial}

theorem local_step {part : Local} {post : Machine → Prop}
    (path : BodyReplay base (link initial) s (localTrace base initial l i part) t)
    (keep : KeepQueue l (ramView p s) (ramView p t)) (done : post t) :
    Total (Step c) (Audit c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body keep) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.LookupAdvance.RISCV64
