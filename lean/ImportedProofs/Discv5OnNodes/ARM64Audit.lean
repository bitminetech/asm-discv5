import ImportedProofs.Discv5OnNodes.ARM64Stream

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

inductive Audit (c : Driver l i d code initial) :
    OnNodes.Op → State → Event → State → Prop where
  | body {s t part} (restore : part = .leave → t.mem = s.mem) :
      Audit c (.body part) s (.body (localTrace initial l i part)) t
  | totalField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .msg_field) (sitePC initial.pc 13))
      (args : FieldArgs l i.query 1 u)
      (entry : Discv5.Requirements.MsgField.ARM64.Entry u (shape i.query))
      (run : Discv5.Requirements.MsgField.ARM64.Completed u t ys) :
      Audit c .totalField s (.totalField (msg_fieldEvents initial.pc) ys) t
  | totalItem {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .item_uint) (sitePC initial.pc 16))
      (args : ItemArgs l i.query 1 u)
      (data : Unchanged l initial.mem u.mem)
      (entry : ItemUInt.ARM64.Entry u)
      (run : ItemUInt.ARM64.Completed u t ys) :
      Audit c .totalItem s (.totalItem (item_uintEvents initial.pc) ys) t
  | loadId {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .load_be) (sitePC initial.pc 29))
      (args : LoadArgs l u)
      (entry : LoadBE.ARM64.Entry u 8)
      (run : LoadBE.ARM64.Completed u t ys) :
      Audit c .loadId s (.loadId (load_beEvents initial.pc) ys) t
  | identify {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .request_match) (sitePC initial.pc 34))
      (args : MatchArgs l i u)
      (data : Supplied l i d u.mem)
      (entry : RequestMatch.ARM64.Entry u)
      (run : RequestMatch.ARM64.Completed u t ys) :
      Audit c .identify s (.identify (request_matchEvents initial.pc) ys) t
  | recordsField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .msg_field) (sitePC initial.pc 21))
      (args : FieldArgs l i.query 2 u)
      (entry : Discv5.Requirements.MsgField.ARM64.Entry u (shape i.query))
      (run : Discv5.Requirements.MsgField.ARM64.Completed u t ys) :
      Audit c .recordsField s (.recordsField (msg_field_2Events initial.pc) ys) t
  | visit {s u t j x ys}
      (called : Handoff l code initial s u (childPC initial.pc .nodes_record) (sitePC initial.pc 88))
      (args : RecordArgs l i j u)
      (entry : NodesRecord.ARM64.Entry (visitLayout l i j x) u c.image)
      (env : NodesRecord.ARM64.Interface entry)
      (run : NodesRecord.ARM64.Run entry ys t)
      (actual : u = (nodes_recordCall initial.pc s)) :
      Audit c (.visit j x) s (.visit (nodes_recordEvents initial.pc) (visitLayout l i j x) ys
        (ys.wrapper u entry.request).length) t
  | retire {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .request_end) (sitePC initial.pc 107))
      (args : EndArgs l (indexOf i) u)
      (entry : RequestEnd.ARM64.Boundary (c.retire s u))
      (run : RequestEnd.ARM64.Execution (c.retire s u) ys t)
      (actual : u = (request_endCall initial.pc s)) :
      Audit c .retire s (.retire (request_endEvents initial.pc) ys) t

variable {c : Driver l i d code initial}

theorem local_step {part : Local} {post : State → Prop}
    (path : Replay initial.pc (continuation initial) s (localTrace initial l i part) t)
    (restore : part = .leave → t.mem = s.mem)
    (done : post t) :
    Total (Step c) (Audit c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body restore) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.OnNodes.ARM64
