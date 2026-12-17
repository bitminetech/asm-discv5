import ImportedProofs.Discv5RequestEnd.X86_64Permit
namespace Discv5.RequestEnd.X86_64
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

variable {c : Driver l i book d code initial}

inductive ChildSafety (auth : MsgFinish.X86_64.Authority) (c : Driver l i book d code initial) :
    RequestEnd.Op → Cpu → Event → Cpu → Prop where
  | body {s t part} (restore : part = .leave → (byteView t.mem) = (byteView s.mem)) :
      ChildSafety auth c (.body part) s (.body (localTrace initial l i part)) t
  | find {s u t ys}
      (called : Handoff l code s u (childPC initial.rip .node_find) (sitePC initial.rip 17))
      (args : FindArgs l initial u)
      (data : ∃ r, Released l i book d code r (byteView u.mem))
      (purpose : i.purpose = 2)
      (entry : NodeFind.X86_64.Entry (findGrant auth) u)
      (run : NodeFind.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, NodeFind.X86_64.Granted (findGrant auth) u e) :
      ChildSafety auth c .find s (.find (node_findEvents initial.rip (top l)) ys) t
  | remove {s u t n ys}
      (called : Handoff l code s u (childPC initial.rip .node_remove) (sitePC initial.rip 38))
      (args : RemoveArgs l (peerBase i n) u)
      (baseAddr : i.nodes = l.state+2096) (hit : peer i = some n)
      (data : Routing l i (byteView u.mem))
      (entry : Requirements.NodeRemove.X86_64.Entry (removeGrant auth) u)
      (run : Requirements.NodeRemove.X86_64.Completed u t ys)
      (grants : (∀ access ∈ ys.filterMap Prod.snd, Requirements.NodeRemove.X86_64.Allowed (removeGrant auth) u access) ∧
      (∀ event ∈ ys, ∃ site : Fin 31, event.1 = Model.NodeRemove.X86_64.sitePC u.rip site ∧
        Requirements.NodeRemove.X86_64.span (Model.NodeRemove.X86_64.codeExtent u.rip) event.1 (Model.NodeRemove.X86_64.instructionAt site).len ∧
        ∀ j < (Model.NodeRemove.X86_64.instructionAt site).len, (removeGrant auth).exec (event.1 + BitVec.ofNat 64 j) ∧
          canonical (event.1 + BitVec.ofNat 64 j) = true)) :
      ChildSafety auth c (.remove n) s (.remove (node_removeEvents initial.rip (top l)) ys) t
  | search {s u t ys}
      (called : Handoff l code s u (childPC initial.rip .candidate_find) (sitePC initial.rip 50))
      (args : SearchArgs l i.lookup.lookup initial u)
      (data : ∃ r, Released l i book d code r (byteView u.mem))
      (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
      (entry : CandidateFind.X86_64.Entry (searchGrant auth) u)
      (run : CandidateFind.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, CandidateFind.X86_64.Granted (searchGrant auth) u e) :
      ChildSafety auth c .search s (.search (candidate_findEvents initial.rip (top l)) ys) t
  | advance {s u t a ys}
      (called : Handoff l code s u (childPC initial.rip .lookup_advance) (sitePC initial.rip 60))
      (args : LaunchArgs l (nextLookup i a).lookup u)
      (data : Launch l (nextLookup i a) book d code (byteView u.mem))
      (change : Writes l (byteView initial.mem) (byteView u.mem) (cleared i :: replies i a))
      (chosen : candidate i = a)
      (entry : LookupAdvance.X86_64.Boundary auth (c.advance a u))
      (run : LookupAdvance.X86_64.Execution (c.advance a u) ys t)
      (grants : LookupAdvance.X86_64.RaceFree auth (c.advance a u) ys t)
      (effects : LookupAdvance.X86_64.Settlement auth (c.advance a u) ys t) :
      ChildSafety auth c (.advance a) s (.advance (lookup_advanceEvents initial.rip (top l)) ys) t

theorem children {op event} (one : Audit auth c op s event t) :
    ChildSafety auth c op s event t := by
  cases one with
  | body restore => exact .body restore
  | find call arg data purpose entry run =>
    have safe := X86_64.discv5_node_find.equal.memorySafety _ _ _ _ entry run
    exact .find call arg data purpose entry run safe.1
  | remove call arg addr hit data entry run =>
    have safe := (X86_64.discv5_node_remove.equal.memorySafety _ _ entry).2 _ _ run
    exact .remove call arg addr hit data entry run safe
  | search call arg data purpose active entry run =>
    have safe := X86_64.discv5_candidate_find.equal.memorySafety _ _ _ _ entry run
    exact .search call arg data purpose active entry run safe.1
  | @advance _ u _ k ys call arg data change chosen entry run =>
    have race := X86_64.discv5_lookup_advance.equal.concurrency
      l _ _ d (borrow l code) u auth (c.advance k u) entry ys t run
    have effects := X86_64.discv5_lookup_advance.equal.effects
      l _ _ d (borrow l code) u auth (c.advance k u) entry ys t run
    exact .advance call arg data change chosen entry run race effects
end Discv5.RequestEnd.X86_64
