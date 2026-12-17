import ImportedProofs.Discv5OnNodes.RISCV64Stream

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

inductive Audit (c : Driver p base l i d code initial) :
    OnNodes.Op → Machine → Event → Machine → Prop where
  | body {s t part} (restore : part = .leave → (ramView p t) = (ramView p s)) :
      Audit c (.body part) s (.body (localTrace base initial l i part)) t
  | totalField {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 20))
      (args : FieldArgs p l i.query 1 u)
      (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p u) u (shape i.query))
      (run : Discv5.Requirements.MsgField.RISCV64.Completed u t ys) :
      Audit c .totalField s (.totalField (msg_fieldEvents base) ys) t
  | totalItem {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .item_uint) (sitePC base 23))
      (args : ItemArgs p l i.query 1 u)
      (data : Unchanged l (ramView p initial) (ramView p u))
      (entry : ItemUInt.RISCV64.Entry (copyPlacement p) u (childPC base .item_uint))
      (run : ItemUInt.RISCV64.Completed (copyPlacement p) (childPC base .item_uint) u t ys) :
      Audit c .totalItem s (.totalItem (item_uintEvents base) ys) t
  | loadId {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .load_be) (sitePC base 36))
      (args : LoadArgs l u)
      (entry : LoadBE.RISCV64.Entry (view p u) u (childPC base .load_be) 8)
      (run : LoadBE.RISCV64.Completed (childPC base .load_be) u t ys) :
      Audit c .loadId s (.loadId (load_beEvents base) ys) t
  | identify {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .request_match) (sitePC base 41))
      (args : MatchArgs l i u)
      (data : Supplied l i d (ramView p u))
      (entry : RequestMatch.RISCV64.Entry p u (childPC base .request_match))
      (run : RequestMatch.RISCV64.Completed (childPC base .request_match) u t ys) :
      Audit c .identify s (.identify (request_matchEvents base) ys) t
  | recordsField {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 28))
      (args : FieldArgs p l i.query 2 u)
      (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p u) u (shape i.query))
      (run : Discv5.Requirements.MsgField.RISCV64.Completed u t ys) :
      Audit c .recordsField s (.recordsField (msg_field_2Events base) ys) t
  | visit {s u t j x ys}
      (called : Handoff p base l code initial s u (childPC base .nodes_record) (sitePC base 93))
      (args : RecordArgs l i j u)
      (entry : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u c.image)
      (env : NodesRecord.RISCV64.Interface entry)
      (run : NodesRecord.RISCV64.Run entry ys t)
      (actual : u = (nodes_recordCall s base l.scratch.base (OnPong.location l i.query j) (record l (indexOf i)).base (lookupAddr l i))) :
      Audit c (.visit j x) s (.visit (nodes_recordEvents base) (visitLayout l i j x) ys
        (ys.wrapper u (childPC base .nodes_record) entry.request).length) t
  | retire {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .request_end) (sitePC base 110))
      (args : EndArgs l (indexOf i) u)
      (entry : RequestEnd.RISCV64.Boundary (c.retire s u))
      (run : RequestEnd.RISCV64.Execution (c.retire s u) ys t)
      (actual : u = (request_endCall s base l.scratch.base (record l (indexOf i)).base)) :
      Audit c .retire s (.retire (request_endEvents base) ys) t

variable {c : Driver p base l i d code initial}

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

end Discv5.OnNodes.RISCV64
