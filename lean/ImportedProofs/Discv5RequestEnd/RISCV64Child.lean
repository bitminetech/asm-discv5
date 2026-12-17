import ImportedProofs.Discv5RequestEnd.RISCV64Permit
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

variable {c : Driver p base l i book d code initial}

inductive ChildSafety (c : Driver p base l i book d code initial) :
    RequestEnd.Op → Machine → Event → Machine → Prop where
  | body {s t part} (restore : part = .leave → (ramView p t) = (ramView p s)) :
      ChildSafety c (.body part) s (.body (localTrace base initial l i part)) t
  | find {s u t ys}
      (called : Handoff p l code s u (childPC base .node_find) (sitePC base 24))
      (args : FindArgs l initial u)
      (data : ∃ r, Released l i book d code r (ramView p u))
      (purpose : i.purpose = 2)
      (entry : NodeFind.RISCV64.Entry p u (childPC base .node_find))
      (run : NodeFind.RISCV64.Completed (childPC base .node_find) u t ys)
      (grants : ∀ e ∈ ys, NodeFind.RISCV64.Granted p u (childPC base .node_find) e) :
      ChildSafety c .find s (.find (node_findEvents base) ys) t
  | remove {s u t n ys}
      (called : Handoff p l code s u (childPC base .node_remove) (sitePC base 44))
      (args : RemoveArgs l (peerBase i n) u)
      (baseAddr : i.nodes = l.state+2096) (hit : peer i = some n)
      (data : Routing l i (ramView p u))
      (entry : Requirements.NodeRemove.RISCV64.Entry (removalMap p) u)
      (run : Requirements.NodeRemove.RISCV64.Completed u t ys)
      (grants : (∀ access ∈ ys.filterMap Model.NodeRemove.RISCV64.Observation.data, Requirements.NodeRemove.RISCV64.Allowed (removalMap p) u access) ∧
      (∀ event ∈ ys, ∀ packet ∈ event.fetches,
        Span (Requirements.NodeRemove.RISCV64.codeExtent u) packet.1 packet.2 ∧ ∀ i < packet.2,
          (removalMap p).executable (packet.1 + BitVec.ofNat 64 i))) :
      ChildSafety c (.remove n) s (.remove (node_removeEvents base) ys) t
  | search {s u t ys}
      (called : Handoff p l code s u (childPC base .candidate_find) (sitePC base 60))
      (args : SearchArgs l i.lookup.lookup initial u)
      (data : ∃ r, Released l i book d code r (ramView p u))
      (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
      (entry : CandidateFind.RISCV64.Entry p u (childPC base .candidate_find))
      (run : CandidateFind.RISCV64.Completed (childPC base .candidate_find) u t ys)
      (grants : ∀ e ∈ ys, CandidateFind.RISCV64.Granted p (childPC base .candidate_find) u e) :
      ChildSafety c .search s (.search (candidate_findEvents base) ys) t
  | advance {s u t a ys}
      (called : Handoff p l code s u (childPC base .lookup_advance) (sitePC base 68))
      (args : LaunchArgs l (nextLookup i a).lookup u)
      (data : Launch l (nextLookup i a) book d code (ramView p u))
      (change : Writes l (ramView p initial) (ramView p u) (cleared i :: replies i a))
      (chosen : candidate i = a)
      (entry : LookupAdvance.RISCV64.Boundary (c.advance a u))
      (run : LookupAdvance.RISCV64.Execution (c.advance a u) ys t)
      (grants : LookupAdvance.RISCV64.RaceFree (c.advance a u) ys t)
      (effects : LookupAdvance.RISCV64.Settlement (c.advance a u) ys t) :
      ChildSafety c (.advance a) s (.advance (lookup_advanceEvents base) ys) t

theorem children {op event} (one : Audit c op s event t) :
    ChildSafety c op s event t := by
  cases one with
  | body restore => exact .body restore
  | find call arg data purpose entry run =>
    have safe := RISCV64.discv5_node_find.equal.memorySafety _ _ _ _ _ entry run
    exact .find call arg data purpose entry run safe.1
  | remove call arg addr hit data entry run =>
    have safe := (RISCV64.discv5_node_remove.equal.memorySafety _ _ entry).2 _ _ run
    exact .remove call arg addr hit data entry run safe
  | search call arg data purpose active entry run =>
    have safe := RISCV64.discv5_candidate_find.equal.memorySafety _ _ _ _ _ entry run
    exact .search call arg data purpose active entry run safe.1
  | @advance _ u _ k ys call arg data change chosen entry run =>
    have race := RISCV64.discv5_lookup_advance.equal.concurrency
      p (childPC base .lookup_advance) l _ _ d (borrow l code) u (c.advance k u) entry ys t run
    have effects := RISCV64.discv5_lookup_advance.equal.effects
      p (childPC base .lookup_advance) l _ _ d (borrow l code) u (c.advance k u) entry ys t run
    exact .advance call arg data change chosen entry run race effects
end Discv5.RequestEnd.RISCV64
