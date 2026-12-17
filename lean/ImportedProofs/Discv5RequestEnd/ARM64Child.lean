import ImportedProofs.Discv5RequestEnd.ARM64Permit
namespace Discv5.RequestEnd.ARM64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

inductive ChildSafety (c : Driver l i book d code initial) :
    RequestEnd.Op → State → Event → State → Prop where
  | body {s t part} (restore : part = .leave → t.mem = s.mem) :
      ChildSafety c (.body part) s (.body (localTrace initial l i part)) t
  | find {s u t ys}
      (called : Handoff l code s u (childPC initial.pc .node_find) (sitePC initial.pc 17))
      (args : FindArgs l initial u)
      (data : ∃ r, Released l i book d code r u.mem)
      (purpose : i.purpose = 2)
      (entry : NodeFind.ARM64.Entry u)
      (run : NodeFind.ARM64.Completed u t ys)
      (grants : ∀ e ∈ ys, NodeFind.ARM64.Granted u e) :
      ChildSafety c .find s (.find (node_findEvents initial.pc) ys) t
  | remove {s u t n ys}
      (called : Handoff l code s u (childPC initial.pc .node_remove) (sitePC initial.pc 37))
      (args : RemoveArgs l (peerBase i n) u)
      (baseAddr : i.nodes = l.state+2096) (hit : peer i = some n)
      (data : Routing l i u.mem)
      (entry : Requirements.NodeRemove.ARM64.Entry u)
      (run : Requirements.NodeRemove.ARM64.Completed u t ys)
      (grants : (∀ access ∈ ys.filterMap Prod.snd, Requirements.NodeRemove.ARM64.Allowed u access) ∧
      (∀ event ∈ ys, u.mem.canExec event.1 4 = true ∧ Requirements.NodeRemove.ARM64.span (Model.NodeRemove.ARM64.codeExtent u.pc) event.1 4)) :
      ChildSafety c (.remove n) s (.remove (node_removeEvents initial.pc) ys) t
  | search {s u t ys}
      (called : Handoff l code s u (childPC initial.pc .candidate_find) (sitePC initial.pc 55))
      (args : SearchArgs l i.lookup.lookup initial u)
      (data : ∃ r, Released l i book d code r u.mem)
      (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
      (entry : CandidateFind.ARM64.Entry u)
      (run : CandidateFind.ARM64.Completed u t ys)
      (grants : ∀ e ∈ ys, CandidateFind.ARM64.Granted u e) :
      ChildSafety c .search s (.search (candidate_findEvents initial.pc) ys) t
  | advance {s u t a ys}
      (called : Handoff l code s u (childPC initial.pc .lookup_advance) (sitePC initial.pc 64))
      (args : LaunchArgs l (nextLookup i a).lookup u)
      (data : Launch l (nextLookup i a) book d code u.mem)
      (change : Writes l initial.mem u.mem (cleared i :: replies i a))
      (chosen : candidate i = a)
      (entry : LookupAdvance.ARM64.Boundary (c.advance a u))
      (run : LookupAdvance.ARM64.Execution (c.advance a u) ys t)
      (grants : LookupAdvance.ARM64.RaceFree (c.advance a u) ys t)
      (effects : LookupAdvance.ARM64.Settlement (c.advance a u) ys t) :
      ChildSafety c (.advance a) s (.advance (lookup_advanceEvents initial.pc) ys) t

theorem children {op event} (one : Audit c op s event t) :
    ChildSafety c op s event t := by
  cases one with
  | body restore => exact .body restore
  | find call arg data purpose entry run =>
    have safe := ARM64.discv5_node_find.equal.memorySafety _ _ _ entry run
    exact .find call arg data purpose entry run safe.1
  | remove call arg addr hit data entry run =>
    have safe := (ARM64.discv5_node_remove.equal.memorySafety _ entry).2 _ _ run
    exact .remove call arg addr hit data entry run safe
  | search call arg data purpose active entry run =>
    have safe := ARM64.discv5_candidate_find.equal.memorySafety _ _ _ entry run
    exact .search call arg data purpose active entry run safe.1
  | @advance _ u _ k ys call arg data change chosen entry run =>
    have race := ARM64.discv5_lookup_advance.equal.concurrency
      l _ _ d (borrow l code) u (c.advance k u) entry ys t run
    have effects := ARM64.discv5_lookup_advance.equal.effects
      l _ _ d (borrow l code) u (c.advance k u) entry ys t run
    exact .advance call arg data change chosen entry run race effects
end Discv5.RequestEnd.ARM64
