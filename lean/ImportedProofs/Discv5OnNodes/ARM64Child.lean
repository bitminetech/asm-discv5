import ImportedProofs.Discv5OnNodes.ARM64Permit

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

variable {c : Driver l i d code initial}

inductive ChildSafety (c : Driver l i d code initial) :
    OnNodes.Op → State → Event → State → Prop where
  | body {s t part} (restore : part = .leave → t.mem = s.mem) :
      ChildSafety c (.body part) s (.body (localTrace initial l i part)) t
  | totalField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .msg_field) (sitePC initial.pc 13))
      (args : FieldArgs l i.query 1 u)
      (entry : Discv5.Requirements.MsgField.ARM64.Entry u (shape i.query))
      (run : Discv5.Requirements.MsgField.ARM64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Prod.snd, Discv5.Requirements.MsgField.ARM64.ReadAllowed u (shape i.query) read) ∧
      (∀ event ∈ ys, u.mem.canExec event.1 4 = true ∧
        ∀ i < 4, (Discv5.Requirements.MsgField.ARM64.codeExtent u).Contains (event.1 + BitVec.ofNat 64 i))) :
      ChildSafety c .totalField s (.totalField (msg_fieldEvents initial.pc) ys) t
  | totalItem {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .item_uint) (sitePC initial.pc 16))
      (args : ItemArgs l i.query 1 u)
      (data : Unchanged l initial.mem u.mem)
      (entry : ItemUInt.ARM64.Entry u)
      (run : ItemUInt.ARM64.Completed u t ys)
      (grants : ∀ e ∈ ys, ItemUInt.ARM64.Granted u e) :
      ChildSafety c .totalItem s (.totalItem (item_uintEvents initial.pc) ys) t
  | loadId {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .load_be) (sitePC initial.pc 29))
      (args : LoadArgs l u)
      (entry : LoadBE.ARM64.Entry u 8)
      (run : LoadBE.ARM64.Completed u t ys)
      (grants : ∀ e ∈ ys, LoadBE.ARM64.Granted u 8 e) :
      ChildSafety c .loadId s (.loadId (load_beEvents initial.pc) ys) t
  | identify {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .request_match) (sitePC initial.pc 34))
      (args : MatchArgs l i u)
      (data : Supplied l i d u.mem)
      (entry : RequestMatch.ARM64.Entry u)
      (run : RequestMatch.ARM64.Completed u t ys)
      (grants : ∀ e ∈ ys, RequestMatch.ARM64.Granted u e) :
      ChildSafety c .identify s (.identify (request_matchEvents initial.pc) ys) t
  | recordsField {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .msg_field) (sitePC initial.pc 21))
      (args : FieldArgs l i.query 2 u)
      (entry : Discv5.Requirements.MsgField.ARM64.Entry u (shape i.query))
      (run : Discv5.Requirements.MsgField.ARM64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Prod.snd, Discv5.Requirements.MsgField.ARM64.ReadAllowed u (shape i.query) read) ∧
      (∀ event ∈ ys, u.mem.canExec event.1 4 = true ∧
        ∀ i < 4, (Discv5.Requirements.MsgField.ARM64.codeExtent u).Contains (event.1 + BitVec.ofNat 64 i))) :
      ChildSafety c .recordsField s (.recordsField (msg_field_2Events initial.pc) ys) t
  | visit {s u t j x ys}
      (called : Handoff l code initial s u (childPC initial.pc .nodes_record) (sitePC initial.pc 88))
      (args : RecordArgs l i j u)
      (entry : NodesRecord.ARM64.Entry (visitLayout l i j x) u c.image)
      (env : NodesRecord.ARM64.Interface entry)
      (run : NodesRecord.ARM64.Run entry ys t)
      (result : NodesRecord.ARM64.Matches entry ys t)
      (protectedOps : NodesRecord.ARM64.Protected env ys)
      (races : NodesRecord.ARM64.RaceFree entry ys)
      (frame : NodesRecord.ARM64.PeerFrame (visitLayout l i j x) u t)
      (actions : NodesRecord.ARM64.Accounted entry t) :
      ChildSafety c (.visit j x) s (.visit (nodes_recordEvents initial.pc) (visitLayout l i j x) ys
        (ys.wrapper u entry.request).length) t
  | retire {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .request_end) (sitePC initial.pc 107))
      (args : EndArgs l (indexOf i) u)
      (entry : RequestEnd.ARM64.Boundary (c.retire s u))
      (run : RequestEnd.ARM64.Execution (c.retire s u) ys t)
      (race : RequestEnd.ARM64.RaceFree (c.retire s u) ys t)
      (effects : RequestEnd.ARM64.Settlement (c.retire s u) ys t) :
      ChildSafety c .retire s (.retire (request_endEvents initial.pc) ys) t

theorem children {op e} (h : Audit c op s e t) : ChildSafety c op s e t := by
  cases h with
  | body re => exact .body re
  | @totalField _ u _ ys call arg en run =>
    have safe := (links.field.memorySafety _ _ en).2 _ _ run
    exact .totalField call arg en run safe
  | @totalItem _ u _ ys call arg data en run =>
    have safe := (links.item.memorySafety _ _ _ en run).1
    exact .totalItem call arg data en run safe
  | @loadId _ u _ ys call arg en run =>
    have safe := (links.load.memorySafety _ _ _ _ en run).1
    exact .loadId call arg en run safe
  | @identify _ u _ ys call arg data en run =>
    have safe := (links.lookup.memorySafety _ _ _ en run).1
    exact .identify call arg data en run safe
  | @recordsField _ u _ ys call arg en run =>
    have safe := (links.field.memorySafety _ _ en).2 _ _ run
    exact .recordsField call arg en run safe
  | @visit _ u _ j x ys call arg en env run _ =>
    have race := links.recordCall.concurrency _ u c.image en env ys t run
    exact .visit call arg en env run (links.recordCall.reference _ u c.image en env ys t run)
      (links.recordCall.memorySafety.2 _ u c.image en env ys t run) race.1 race.2
      (links.recordCall.abi _ u c.image en env ys t run).effects
  | @retire _ u _ ys call arg en run _ =>
    have race := links.finish.concurrency _ _ _ _ _ _ _ en ys t run
    have effects := links.finish.effects _ _ _ _ _ _ _ en ys t run
    exact .retire call arg en run race effects

end Discv5.OnNodes.ARM64
