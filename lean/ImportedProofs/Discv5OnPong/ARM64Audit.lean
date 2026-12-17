import ImportedProofs.Discv5OnPong.ARM64FindPost
import ImportedProofs.Discv5OnPong.ARM64MatchPost
import ImportedProofs.Discv5OnPong.ARM64Stream
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

inductive Audit (c : Driver l i d code initial) :
    OnPong.Op → State → Event → State → Prop where
  | body {s t part} (restore : part = .leave → t.mem = s.mem) :
      Audit c (.body part) s (.body (localTrace initial l i d part)) t
  | seqField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .msg_field) (sitePC initial.pc 13))
      (args : FieldArgs l i.query 1 u)
      (entry : Discv5.Requirements.MsgField.ARM64.Entry u (shape i.query))
      (run : Discv5.Requirements.MsgField.ARM64.Completed u t ys) :
      Audit c .seqField s (.seqField (msg_fieldEvents initial.pc) ys) t
  | seqItem {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .item_uint) (sitePC initial.pc 16))
      (args : ItemArgs l i.query 1 u)
      (data : Unchanged l initial.mem u.mem)
      (entry : ItemUInt.ARM64.Entry u)
      (run : ItemUInt.ARM64.Completed u t ys) :
      Audit c .seqItem s (.seqItem (item_uintEvents initial.pc) ys) t
  | loadId {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .load_be) (sitePC initial.pc 21))
      (args : LoadArgs l u)
      (entry : LoadBE.ARM64.Entry u 8)
      (run : LoadBE.ARM64.Completed u t ys) :
      Audit c .loadId s (.loadId (load_beEvents initial.pc) ys) t
  | identify {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .request_match) (sitePC initial.pc 26))
      (args : MatchArgs l i u)
      (data : Supplied l i d u.mem)
      (entry : RequestMatch.ARM64.Entry u)
      (run : RequestMatch.ARM64.Completed u t ys) :
      Audit c .identify s (.identify (request_matchEvents initial.pc) ys) t
  | ipField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .msg_field) (sitePC initial.pc 31))
      (args : FieldArgs l i.query 2 u)
      (entry : Discv5.Requirements.MsgField.ARM64.Entry u (shape i.query))
      (run : Discv5.Requirements.MsgField.ARM64.Completed u t ys) :
      Audit c .ipField s (.ipField (msg_field_4Events initial.pc) ys) t
  | portField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .msg_field) (sitePC initial.pc 44))
      (args : FieldArgs l i.query 3 u)
      (entry : Discv5.Requirements.MsgField.ARM64.Entry u (shape i.query))
      (run : Discv5.Requirements.MsgField.ARM64.Completed u t ys) :
      Audit c .portField s (.portField (msg_field_5Events initial.pc) ys) t
  | portItem {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .item_uint) (sitePC initial.pc 47))
      (args : ItemArgs l i.query 3 u)
      (data : Unchanged l initial.mem u.mem)
      (entry : ItemUInt.ARM64.Entry u)
      (run : ItemUInt.ARM64.Completed u t ys) :
      Audit c .portItem s (.portItem (item_uint_6Events initial.pc) ys) t
  | reserve {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .action) (sitePC initial.pc 55))
      (args : ActionArgs l u)
      (data : Supplied l i d u.mem)
      (entry : Action.ARM64.Entry d.capacity u)
      (run : Action.ARM64.Completed u t ys) :
      Audit c .reserve s (.reserve (actionEvents initial.pc) ys) t
  | copyIP {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .copy) (sitePC initial.pc 70))
      (args : CopyArgs (baseAt l d 32) (addr l s.mem (ipRoot l i.query)) (seen i).bytes.length u)
      (data : OnPong.start s.mem (ipRoot l i.query) = OnPong.start initial.mem (ipRoot l i.query))
      (entry : Copy.ARM64.Entry u)
      (run : Copy.ARM64.Completed u t ys) :
      Audit c .copyIP s (.copyIP (copyEvents initial.pc) ys) t
  | copyId {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .copy) (sitePC initial.pc 74))
      (args : CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 u)
      (entry : Copy.ARM64.Entry u)
      (run : Copy.ARM64.Completed u t ys) :
      Audit c .copyId s (.copyId (copy_9Events initial.pc) ys) t
  | retire {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .request_end) (sitePC initial.pc 78))
      (args : EndArgs l (indexOf i) u)
      (entry : RequestEnd.ARM64.Boundary (c.retire u))
      (run : RequestEnd.ARM64.Execution (c.retire u) ys t) :
      Audit c .retire s (.retire (request_endEvents initial.pc) ys) t
  | find {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .node_find) (sitePC initial.pc 81))
      (args : FindArgs l (indexOf i) u)
      (data : Searchable l i (indexOf i) u.mem)
      (entry : NodeFind.ARM64.Entry u)
      (run : NodeFind.ARM64.Completed u t ys) :
      Audit c .find s (.find (node_findEvents initial.pc) ys) t
  | request {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .request_start) (sitePC initial.pc 92))
      (args : RefreshArgs l (peerOf i) u)
      (entry : RequestStart.ARM64.Boundary (c.request u))
      (run : RequestStart.ARM64.Execution (c.request u) ys t) :
      Audit c .request s (.request (request_startEvents initial.pc) ys) t

variable {c : Driver l i d code initial}

theorem local_step {part : Local} {post : State → Prop}
    (path : Replay initial.pc (continuation initial) s (localTrace initial l i d part) t)
    (restore : part = .leave → t.mem = s.mem)
    (done : post t) :
    Total (Step c) (Audit c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body restore) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.OnPong.ARM64
