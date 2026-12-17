import ImportedProofs.Discv5RequestEnd.X86_64Invariant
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

def findGrant (auth : MsgFinish.X86_64.Authority) : NodeFind.X86_64.Authority :=
  ⟨⟨auth.readable,auth.executable⟩,auth.writable⟩

def removeGrant (auth : MsgFinish.X86_64.Authority) : Requirements.NodeRemove.X86_64.Authority :=
  ⟨auth.readable,auth.writable,auth.executable⟩

def searchGrant (auth : MsgFinish.X86_64.Authority) : CandidateFind.X86_64.Authority :=
  ⟨⟨auth.readable,auth.executable⟩,auth.writable⟩

inductive Audit (auth : MsgFinish.X86_64.Authority) (c : Driver l i book d code initial) :
    RequestEnd.Op → Cpu → Event → Cpu → Prop where
  | body {s t part} (restore : part = .leave → (byteView t.mem) = (byteView s.mem)) :
      Audit auth c (.body part) s (.body (localTrace initial l i part)) t
  | find {s u t ys}
      (called : Handoff l code s u (childPC initial.rip .node_find) (sitePC initial.rip 17))
      (args : FindArgs l initial u)
      (data : ∃ r, Released l i book d code r (byteView u.mem))
      (purpose : i.purpose = 2)
      (entry : NodeFind.X86_64.Entry (findGrant auth) u)
      (run : NodeFind.X86_64.Completed u t ys) :
      Audit auth c .find s (.find (node_findEvents initial.rip (top l)) ys) t
  | remove {s u t n ys}
      (called : Handoff l code s u (childPC initial.rip .node_remove) (sitePC initial.rip 38))
      (args : RemoveArgs l (peerBase i n) u)
      (baseAddr : i.nodes = l.state+2096) (hit : peer i = some n)
      (data : Routing l i (byteView u.mem))
      (entry : Requirements.NodeRemove.X86_64.Entry (removeGrant auth) u)
      (run : Requirements.NodeRemove.X86_64.Completed u t ys) :
      Audit auth c (.remove n) s (.remove (node_removeEvents initial.rip (top l)) ys) t
  | search {s u t ys}
      (called : Handoff l code s u (childPC initial.rip .candidate_find) (sitePC initial.rip 50))
      (args : SearchArgs l i.lookup.lookup initial u)
      (data : ∃ r, Released l i book d code r (byteView u.mem))
      (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
      (entry : CandidateFind.X86_64.Entry (searchGrant auth) u)
      (run : CandidateFind.X86_64.Completed u t ys) :
      Audit auth c .search s (.search (candidate_findEvents initial.rip (top l)) ys) t
  | advance {s u t a ys}
      (called : Handoff l code s u (childPC initial.rip .lookup_advance) (sitePC initial.rip 60))
      (args : LaunchArgs l (nextLookup i a).lookup u)
      (data : Launch l (nextLookup i a) book d code (byteView u.mem))
      (change : Writes l (byteView initial.mem) (byteView u.mem) (cleared i :: replies i a))
      (chosen : candidate i = a)
      (entry : LookupAdvance.X86_64.Boundary auth (c.advance a u))
      (run : LookupAdvance.X86_64.Execution (c.advance a u) ys t) :
      Audit auth c (.advance a) s (.advance (lookup_advanceEvents initial.rip (top l)) ys) t

variable {c : Driver l i book d code initial}

theorem local_step {part : Local} {post : Cpu → Prop}
    (path : Replay initial.rip (continuation initial) s (localTrace initial l i part) t)
    (restore : part = .leave → (byteView t.mem) = (byteView s.mem))
    (done : post t) :
    Total (Step c) (Audit auth c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body restore) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.RequestEnd.X86_64
