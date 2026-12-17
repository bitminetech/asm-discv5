import ImportedProofs.Discv5OnPong.X86_64FindPost
import ImportedProofs.Discv5OnPong.X86_64MatchPost
import ImportedProofs.Discv5OnPong.X86_64Stream
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

def loadGrant (auth : MsgFinish.X86_64.Authority) : LoadBE.X86_64.Authority :=
  ⟨auth.readable,auth.executable⟩

def matchGrant (auth : MsgFinish.X86_64.Authority) : RequestMatch.X86_64.Authority :=
  ⟨⟨auth.readable,auth.executable⟩,auth.writable⟩

def actionGrant (auth : MsgFinish.X86_64.Authority) : Action.X86_64.Grants :=
  ⟨auth.executable,auth.readable,auth.writable⟩

def copyGrant (auth : MsgFinish.X86_64.Authority) : Copy.X86_64.Grants :=
  ⟨auth.executable,auth.readable,auth.writable⟩

inductive Audit (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) :
    OnPong.Op → Cpu → Event → Cpu → Prop where
  | body {s t part} (restore : part = .leave → (byteView t.mem) = (byteView s.mem)) :
      Audit auth c (.body part) s (.body (localTrace initial l i d part)) t
  | seqField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .msg_field) (sitePC initial.rip 12))
      (args : FieldArgs l i.query 1 u)
      (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) u (shape i.query))
      (run : Discv5.Requirements.MsgField.X86_64.Completed u t ys) :
      Audit auth c .seqField s (.seqField (msg_fieldEvents initial.rip (top l)) ys) t
  | seqItem {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .item_uint) (sitePC initial.rip 15))
      (args : ItemArgs l i.query 1 u)
      (data : Unchanged l (byteView initial.mem) (byteView u.mem))
      (entry : ItemUInt.X86_64.Entry (itemAuthority auth) u)
      (run : ItemUInt.X86_64.Completed u t ys) :
      Audit auth c .seqItem s (.seqItem (item_uintEvents initial.rip (top l)) ys) t
  | loadId {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .load_be) (sitePC initial.rip 21))
      (args : LoadArgs l u)
      (entry : LoadBE.X86_64.Entry (loadGrant auth) u 8)
      (run : LoadBE.X86_64.Completed u t ys) :
      Audit auth c .loadId s (.loadId (load_beEvents initial.rip (top l)) ys) t
  | identify {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .request_match) (sitePC initial.rip 26))
      (args : MatchArgs l i u)
      (data : Supplied l i d (byteView u.mem))
      (entry : RequestMatch.X86_64.Entry (matchGrant auth) u)
      (run : RequestMatch.X86_64.Completed u t ys) :
      Audit auth c .identify s (.identify (request_matchEvents initial.rip (top l)) ys) t
  | ipField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .msg_field) (sitePC initial.rip 32))
      (args : FieldArgs l i.query 2 u)
      (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) u (shape i.query))
      (run : Discv5.Requirements.MsgField.X86_64.Completed u t ys) :
      Audit auth c .ipField s (.ipField (msg_field_4Events initial.rip (top l)) ys) t
  | portField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .msg_field) (sitePC initial.rip 45))
      (args : FieldArgs l i.query 3 u)
      (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) u (shape i.query))
      (run : Discv5.Requirements.MsgField.X86_64.Completed u t ys) :
      Audit auth c .portField s (.portField (msg_field_5Events initial.rip (top l)) ys) t
  | portItem {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .item_uint) (sitePC initial.rip 48))
      (args : ItemArgs l i.query 3 u)
      (data : Unchanged l (byteView initial.mem) (byteView u.mem))
      (entry : ItemUInt.X86_64.Entry (itemAuthority auth) u)
      (run : ItemUInt.X86_64.Completed u t ys) :
      Audit auth c .portItem s (.portItem (item_uint_6Events initial.rip (top l)) ys) t
  | reserve {s u t ys mid}
      (called : Handoff l code initial mid u (childPC initial.rip .action) (sitePC initial.rip 57))
      (args : ActionArgs l u)
      (data : Supplied l i d (byteView u.mem))
      (entry : Action.X86_64.Entry (actionGrant auth) d.capacity u)
      (run : Action.X86_64.Completed u t ys) :
      Audit auth c .reserve s (.reserve (takePortTrace initial.rip (top l) ++ actionEvents initial.rip (top l)) ys) t
  | copyIP {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .copy) (sitePC initial.rip 72))
      (args : CopyArgs (baseAt l d 32) (addr l (byteView s.mem) (ipRoot l i.query)) (seen i).bytes.length u)
      (data : OnPong.start (byteView s.mem) (ipRoot l i.query) = OnPong.start (byteView initial.mem) (ipRoot l i.query))
      (entry : Copy.X86_64.Entry (copyGrant auth) u)
      (run : Copy.X86_64.Completed u t ys) :
      Audit auth c .copyIP s (.copyIP (copyEvents initial.rip (top l)) ys) t
  | copyId {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .copy) (sitePC initial.rip 76))
      (args : CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 u)
      (entry : Copy.X86_64.Entry (copyGrant auth) u)
      (run : Copy.X86_64.Completed u t ys) :
      Audit auth c .copyId s (.copyId (copy_9Events initial.rip (top l)) ys) t
  | retire {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .request_end) (sitePC initial.rip 80))
      (args : EndArgs l (indexOf i) u)
      (entry : RequestEnd.X86_64.Boundary auth (c.retire u))
      (run : RequestEnd.X86_64.Execution (c.retire u) ys t) :
      Audit auth c .retire s (.retire (request_endEvents initial.rip (top l)) ys) t
  | find {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .node_find) (sitePC initial.rip 83))
      (args : FindArgs l (indexOf i) u)
      (data : Searchable l i (indexOf i) (byteView u.mem))
      (entry : NodeFind.X86_64.Entry (RequestEnd.X86_64.findGrant auth) u)
      (run : NodeFind.X86_64.Completed u t ys) :
      Audit auth c .find s (.find (node_findEvents initial.rip (top l)) ys) t
  | request {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .request_start) (sitePC initial.rip 94))
      (args : RefreshArgs l (peerOf i) u)
      (entry : RequestStart.X86_64.Boundary auth (c.request u))
      (run : RequestStart.X86_64.Execution (c.request u) ys t) :
      Audit auth c .request s (.request (request_startEvents initial.rip (top l)) ys) t

variable {c : Driver l i d code initial}

theorem local_step {part : Local} {post : Cpu → Prop}
    (path : Replay initial.rip (continuation initial) s (localTrace initial l i d part) t)
    (restore : part = .leave → (byteView t.mem) = (byteView s.mem))
    (done : post t) :
    Total (Step c) (Audit auth c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body restore) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.OnPong.X86_64
