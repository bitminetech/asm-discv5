import ImportedProofs.Discv5RequestEnd.RISCV64Invariant
noncomputable section

namespace Discv5.RequestEnd.RISCV64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

inductive Audit (c : Driver p base l i book d code initial) :
    RequestEnd.Op → Machine → Event → Machine → Prop where
  | body {s t part} (restore : part = .leave → (ramView p t) = (ramView p s)) :
      Audit c (.body part) s (.body (localTrace base initial l i part)) t
  | find {s u t ys}
      (called : Handoff p l code s u (childPC base .node_find) (sitePC base 24))
      (args : FindArgs l initial u)
      (data : ∃ r, Released l i book d code r (ramView p u))
      (purpose : i.purpose = 2)
      (entry : NodeFind.RISCV64.Entry p u (childPC base .node_find))
      (run : NodeFind.RISCV64.Completed (childPC base .node_find) u t ys) :
      Audit c .find s (.find (node_findEvents base) ys) t
  | remove {s u t n ys}
      (called : Handoff p l code s u (childPC base .node_remove) (sitePC base 44))
      (args : RemoveArgs l (peerBase i n) u)
      (baseAddr : i.nodes = l.state+2096) (hit : peer i = some n)
      (data : Routing l i (ramView p u))
      (entry : Requirements.NodeRemove.RISCV64.Entry (removalMap p) u)
      (run : Requirements.NodeRemove.RISCV64.Completed u t ys) :
      Audit c (.remove n) s (.remove (node_removeEvents base) ys) t
  | search {s u t ys}
      (called : Handoff p l code s u (childPC base .candidate_find) (sitePC base 60))
      (args : SearchArgs l i.lookup.lookup initial u)
      (data : ∃ r, Released l i book d code r (ramView p u))
      (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
      (entry : CandidateFind.RISCV64.Entry p u (childPC base .candidate_find))
      (run : CandidateFind.RISCV64.Completed (childPC base .candidate_find) u t ys) :
      Audit c .search s (.search (candidate_findEvents base) ys) t
  | advance {s u t a ys}
      (called : Handoff p l code s u (childPC base .lookup_advance) (sitePC base 68))
      (args : LaunchArgs l (nextLookup i a).lookup u)
      (data : Launch l (nextLookup i a) book d code (ramView p u))
      (change : Writes l (ramView p initial) (ramView p u) (cleared i :: replies i a))
      (chosen : candidate i = a)
      (entry : LookupAdvance.RISCV64.Boundary (c.advance a u))
      (run : LookupAdvance.RISCV64.Execution (c.advance a u) ys t) :
      Audit c (.advance a) s (.advance (lookup_advanceEvents base) ys) t

variable {c : Driver p base l i book d code initial}

theorem local_step {part : Local} {post : Machine → Prop}
    (path : BodyReplay base (link initial) s (localTrace base initial l i part) t)
    (restore : part = .leave → (ramView p t) = (ramView p s))
    (done : post t) :
    Total (Step c) (Audit c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body restore) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.RequestEnd.RISCV64
