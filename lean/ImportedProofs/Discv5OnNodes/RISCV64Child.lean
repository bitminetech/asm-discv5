import ImportedProofs.Discv5OnNodes.RISCV64Permit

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

variable {c : Driver p base l i d code initial}

inductive ChildSafety (c : Driver p base l i d code initial) :
    OnNodes.Op → Machine → Event → Machine → Prop where
  | body {s t part} (restore : part = .leave → (ramView p t) = (ramView p s)) :
      ChildSafety c (.body part) s (.body (localTrace base initial l i part)) t
  | totalField {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 20))
      (args : FieldArgs p l i.query 1 u)
      (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p u) u (shape i.query))
      (run : Discv5.Requirements.MsgField.RISCV64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Discv5.Model.MsgField.RISCV64.Observation.data,
        read.2 = 8 ∧ Discv5.Model.MsgField.RISCV64.authorizes (Discv5.Requirements.MsgField.RISCV64.headerExtent u) (Discv5.Requirements.MsgField.RISCV64.recordExtent (view p u) u (shape i.query)) read.1 read.2 ∧
        ∀ i < read.2, (view p u).readable (read.1 + BitVec.ofNat 64 i)) ∧
      (∀ observation ∈ ys, ∀ (fetch : Address × Nat), fetch ∈ observation.fetches →
        Span (Discv5.Requirements.MsgField.RISCV64.codeExtent u) fetch.1 fetch.2 ∧ ∀ i < fetch.2,
          (view p u).executable (fetch.1 + BitVec.ofNat 64 i))) :
      ChildSafety c .totalField s (.totalField (msg_fieldEvents base) ys) t
  | totalItem {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .item_uint) (sitePC base 23))
      (args : ItemArgs p l i.query 1 u)
      (data : Unchanged l (ramView p initial) (ramView p u))
      (entry : ItemUInt.RISCV64.Entry (copyPlacement p) u (childPC base .item_uint))
      (run : ItemUInt.RISCV64.Completed (copyPlacement p) (childPC base .item_uint) u t ys)
      (grants : ∀ e ∈ ys, ItemUInt.RISCV64.Granted (copyPlacement p) (childPC base .item_uint) u e) :
      ChildSafety c .totalItem s (.totalItem (item_uintEvents base) ys) t
  | loadId {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .load_be) (sitePC base 36))
      (args : LoadArgs l u)
      (entry : LoadBE.RISCV64.Entry (view p u) u (childPC base .load_be) 8)
      (run : LoadBE.RISCV64.Completed (childPC base .load_be) u t ys)
      (grants : ∀ e ∈ ys, LoadBE.RISCV64.Granted (view p u) (childPC base .load_be) u 8 e) :
      ChildSafety c .loadId s (.loadId (load_beEvents base) ys) t
  | identify {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .request_match) (sitePC base 41))
      (args : MatchArgs l i u)
      (data : Supplied l i d (ramView p u))
      (entry : RequestMatch.RISCV64.Entry p u (childPC base .request_match))
      (run : RequestMatch.RISCV64.Completed (childPC base .request_match) u t ys)
      (grants : ∀ e ∈ ys, RequestMatch.RISCV64.Granted p u (childPC base .request_match) e) :
      ChildSafety c .identify s (.identify (request_matchEvents base) ys) t
  | recordsField {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 28))
      (args : FieldArgs p l i.query 2 u)
      (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p u) u (shape i.query))
      (run : Discv5.Requirements.MsgField.RISCV64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Discv5.Model.MsgField.RISCV64.Observation.data,
        read.2 = 8 ∧ Discv5.Model.MsgField.RISCV64.authorizes (Discv5.Requirements.MsgField.RISCV64.headerExtent u) (Discv5.Requirements.MsgField.RISCV64.recordExtent (view p u) u (shape i.query)) read.1 read.2 ∧
        ∀ i < read.2, (view p u).readable (read.1 + BitVec.ofNat 64 i)) ∧
      (∀ observation ∈ ys, ∀ (fetch : Address × Nat), fetch ∈ observation.fetches →
        Span (Discv5.Requirements.MsgField.RISCV64.codeExtent u) fetch.1 fetch.2 ∧ ∀ i < fetch.2,
          (view p u).executable (fetch.1 + BitVec.ofNat 64 i))) :
      ChildSafety c .recordsField s (.recordsField (msg_field_2Events base) ys) t
  | visit {s u t j x ys}
      (called : Handoff p base l code initial s u (childPC base .nodes_record) (sitePC base 93))
      (args : RecordArgs l i j u)
      (entry : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u c.image)
      (env : NodesRecord.RISCV64.Interface entry)
      (run : NodesRecord.RISCV64.Run entry ys t)
      (result : NodesRecord.RISCV64.Matches entry ys t)
      (protectedOps : NodesRecord.RISCV64.Protected env ys)
      (races : NodesRecord.RISCV64.RaceFree entry ys)
      (frame : NodesRecord.RISCV64.PeerFrame (visitLayout l i j x) p u t)
      (actions : NodesRecord.RISCV64.Accounted entry t) :
      ChildSafety c (.visit j x) s (.visit (nodes_recordEvents base) (visitLayout l i j x) ys
        (ys.wrapper u (childPC base .nodes_record) entry.request).length) t
  | retire {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .request_end) (sitePC base 110))
      (args : EndArgs l (indexOf i) u)
      (entry : RequestEnd.RISCV64.Boundary (c.retire s u))
      (run : RequestEnd.RISCV64.Execution (c.retire s u) ys t)
      (race : RequestEnd.RISCV64.RaceFree (c.retire s u) ys t)
      (effects : RequestEnd.RISCV64.Settlement (c.retire s u) ys t) :
      ChildSafety c .retire s (.retire (request_endEvents base) ys) t

theorem children {op e} (h : Audit c op s e t) : ChildSafety c op s e t := by
  cases h with
  | body re => exact .body re
  | @totalField _ u _ ys call arg en run =>
    have safe := (links.field.memorySafety _ _ _ en).2 _ _ run
    exact .totalField call arg en run safe
  | @totalItem _ u _ ys call arg data en run =>
    have safe := (links.item.memorySafety _ _ _ _ _ en run).1
    exact .totalItem call arg data en run safe
  | @loadId _ u _ ys call arg en run =>
    have safe := (links.load.memorySafety _ _ _ _ _ _ en run).1
    exact .loadId call arg en run safe
  | @identify _ u _ ys call arg data en run =>
    have safe := (links.lookup.memorySafety _ _ _ _ _ en run).1
    exact .identify call arg data en run safe
  | @recordsField _ u _ ys call arg en run =>
    have safe := (links.field.memorySafety _ _ _ en).2 _ _ run
    exact .recordsField call arg en run safe
  | @visit _ u _ j x ys call arg en env run _ =>
    have race := links.recordCall.concurrency _ _ _ u c.image en env ys t run
    exact .visit call arg en env run (links.recordCall.reference _ _ _ u c.image en env ys t run)
      (links.recordCall.memorySafety.2 _ _ _ u c.image en env ys t run) race.1 race.2
      (links.recordCall.abi _ _ _ u c.image en env ys t run).effects
  | @retire _ u _ ys call arg en run _ =>
    have race := links.finish.concurrency _ _ _ _ _ _ _ _ _ en ys t run
    have effects := links.finish.effects _ _ _ _ _ _ _ _ _ en ys t run
    exact .retire call arg en run race effects

end Discv5.OnNodes.RISCV64
