import ImportedProofs.Discv5OnPong.RISCV64FindPost
import ImportedProofs.Discv5OnPong.RISCV64MatchPost
import ImportedProofs.Discv5OnPong.RISCV64Stream
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

inductive Audit (c : Driver p base l i d code initial) :
    OnPong.Op → Machine → Event → Machine → Prop where
  | body {s t part} (restore : part = .leave → (ramView p t) = (ramView p s)) :
      Audit c (.body part) s (.body (localTrace base initial l i d part)) t
  | seqField {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 20))
      (args : FieldArgs p l i.query 1 u)
      (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p u) u (shape i.query))
      (run : Discv5.Requirements.MsgField.RISCV64.Completed u t ys) :
      Audit c .seqField s (.seqField (msg_fieldEvents base) ys) t
  | seqItem {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .item_uint) (sitePC base 23))
      (args : ItemArgs p l i.query 1 u)
      (data : Unchanged l (ramView p initial) (ramView p u))
      (entry : ItemUInt.RISCV64.Entry (copyPlacement p) u (childPC base .item_uint))
      (run : ItemUInt.RISCV64.Completed (copyPlacement p) (childPC base .item_uint) u t ys) :
      Audit c .seqItem s (.seqItem (item_uintEvents base) ys) t
  | loadId {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .load_be) (sitePC base 28))
      (args : LoadArgs l u)
      (entry : LoadBE.RISCV64.Entry (view p u) u (childPC base .load_be) 8)
      (run : LoadBE.RISCV64.Completed (childPC base .load_be) u t ys) :
      Audit c .loadId s (.loadId (load_beEvents base) ys) t
  | identify {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .request_match) (sitePC base 33))
      (args : MatchArgs l i u)
      (data : Supplied l i d (ramView p u))
      (entry : RequestMatch.RISCV64.Entry p u (childPC base .request_match))
      (run : RequestMatch.RISCV64.Completed (childPC base .request_match) u t ys) :
      Audit c .identify s (.identify (request_matchEvents base) ys) t
  | ipField {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 38))
      (args : FieldArgs p l i.query 2 u)
      (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p u) u (shape i.query))
      (run : Discv5.Requirements.MsgField.RISCV64.Completed u t ys) :
      Audit c .ipField s (.ipField (msg_field_4Events base) ys) t
  | portField {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 51))
      (args : FieldArgs p l i.query 3 u)
      (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p u) u (shape i.query))
      (run : Discv5.Requirements.MsgField.RISCV64.Completed u t ys) :
      Audit c .portField s (.portField (msg_field_5Events base) ys) t
  | portItem {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .item_uint) (sitePC base 54))
      (args : ItemArgs p l i.query 3 u)
      (data : Unchanged l (ramView p initial) (ramView p u))
      (entry : ItemUInt.RISCV64.Entry (copyPlacement p) u (childPC base .item_uint))
      (run : ItemUInt.RISCV64.Completed (copyPlacement p) (childPC base .item_uint) u t ys) :
      Audit c .portItem s (.portItem (item_uint_6Events base) ys) t
  | reserve {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .action) (sitePC base 62))
      (args : ActionArgs l u)
      (data : Supplied l i d (ramView p u))
      (entry : Action.RISCV64.Entry p d.capacity u (childPC base .action))
      (run : Action.RISCV64.Completed (childPC base .action) u t ys) :
      Audit c .reserve s (.reserve (actionEvents base) ys) t
  | copyIP {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .copy) (sitePC base 78))
      (args : CopyArgs (baseAt l d 32) (addr l (ramView p s) (ipRoot l i.query)) (seen i).bytes.length u)
      (data : OnPong.start (ramView p s) (ipRoot l i.query) = OnPong.start (ramView p initial) (ipRoot l i.query))
      (entry : Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) u)
      (run : Copy.RISCV64.Call (childPC base .copy) u t ys) :
      Audit c .copyIP s (.copyIP (copyEvents base) ys) t
  | copyId {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .copy) (sitePC base 82))
      (args : CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 u)
      (entry : Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) u)
      (run : Copy.RISCV64.Call (childPC base .copy) u t ys) :
      Audit c .copyId s (.copyId (copy_9Events base) ys) t
  | retire {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .request_end) (sitePC base 86))
      (args : EndArgs l (indexOf i) u)
      (entry : RequestEnd.RISCV64.Boundary (c.retire u))
      (run : RequestEnd.RISCV64.Execution (c.retire u) ys t) :
      Audit c .retire s (.retire (request_endEvents base) ys) t
  | find {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .node_find) (sitePC base 89))
      (args : FindArgs l (indexOf i) u)
      (data : Searchable l i (indexOf i) (ramView p u))
      (entry : NodeFind.RISCV64.Entry p u (childPC base .node_find))
      (run : NodeFind.RISCV64.Completed (childPC base .node_find) u t ys) :
      Audit c .find s (.find (node_findEvents base) ys) t
  | request {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .request_start) (sitePC base 99))
      (args : RefreshArgs l (peerOf i) u)
      (entry : RequestStart.RISCV64.Boundary (c.request u))
      (run : RequestStart.RISCV64.Execution (c.request u) ys t) :
      Audit c .request s (.request (request_startEvents base) ys) t

variable {c : Driver p base l i d code initial}

theorem local_step {part : Local} {post : Machine → Prop}
    (path : BodyReplay base (link initial) s (localTrace base initial l i d part) t)
    (restore : part = .leave → (ramView p t) = (ramView p s))
    (done : post t) :
    Total (Step c) (Audit c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body restore) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.OnPong.RISCV64
