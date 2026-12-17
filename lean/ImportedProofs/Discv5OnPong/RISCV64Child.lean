import ImportedProofs.Discv5OnPong.RISCV64Permit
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

variable {c : Driver p base l i d code initial}

inductive ChildSafety (c : Driver p base l i d code initial) :
    OnPong.Op → Machine → Event → Machine → Prop where
  | body {s t part} (restore : part = .leave → (ramView p t) = (ramView p s)) :
      ChildSafety c (.body part) s (.body (localTrace base initial l i d part)) t
  | seqField {s u t ys}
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
      ChildSafety c .seqField s (.seqField (msg_fieldEvents base) ys) t
  | seqItem {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .item_uint) (sitePC base 23))
      (args : ItemArgs p l i.query 1 u)
      (data : Unchanged l (ramView p initial) (ramView p u))
      (entry : ItemUInt.RISCV64.Entry (copyPlacement p) u (childPC base .item_uint))
      (run : ItemUInt.RISCV64.Completed (copyPlacement p) (childPC base .item_uint) u t ys)
      (grants : ∀ e ∈ ys, ItemUInt.RISCV64.Granted (copyPlacement p) (childPC base .item_uint) u e) :
      ChildSafety c .seqItem s (.seqItem (item_uintEvents base) ys) t
  | loadId {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .load_be) (sitePC base 28))
      (args : LoadArgs l u)
      (entry : LoadBE.RISCV64.Entry (view p u) u (childPC base .load_be) 8)
      (run : LoadBE.RISCV64.Completed (childPC base .load_be) u t ys)
      (grants : ∀ e ∈ ys, LoadBE.RISCV64.Granted (view p u) (childPC base .load_be) u 8 e) :
      ChildSafety c .loadId s (.loadId (load_beEvents base) ys) t
  | identify {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .request_match) (sitePC base 33))
      (args : MatchArgs l i u)
      (data : Supplied l i d (ramView p u))
      (entry : RequestMatch.RISCV64.Entry p u (childPC base .request_match))
      (run : RequestMatch.RISCV64.Completed (childPC base .request_match) u t ys)
      (grants : ∀ e ∈ ys, RequestMatch.RISCV64.Granted p u (childPC base .request_match) e) :
      ChildSafety c .identify s (.identify (request_matchEvents base) ys) t
  | ipField {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 38))
      (args : FieldArgs p l i.query 2 u)
      (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p u) u (shape i.query))
      (run : Discv5.Requirements.MsgField.RISCV64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Discv5.Model.MsgField.RISCV64.Observation.data,
        read.2 = 8 ∧ Discv5.Model.MsgField.RISCV64.authorizes (Discv5.Requirements.MsgField.RISCV64.headerExtent u) (Discv5.Requirements.MsgField.RISCV64.recordExtent (view p u) u (shape i.query)) read.1 read.2 ∧
        ∀ i < read.2, (view p u).readable (read.1 + BitVec.ofNat 64 i)) ∧
      (∀ observation ∈ ys, ∀ (fetch : Address × Nat), fetch ∈ observation.fetches →
        Span (Discv5.Requirements.MsgField.RISCV64.codeExtent u) fetch.1 fetch.2 ∧ ∀ i < fetch.2,
          (view p u).executable (fetch.1 + BitVec.ofNat 64 i))) :
      ChildSafety c .ipField s (.ipField (msg_field_4Events base) ys) t
  | portField {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .msg_field) (sitePC base 51))
      (args : FieldArgs p l i.query 3 u)
      (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p u) u (shape i.query))
      (run : Discv5.Requirements.MsgField.RISCV64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Discv5.Model.MsgField.RISCV64.Observation.data,
        read.2 = 8 ∧ Discv5.Model.MsgField.RISCV64.authorizes (Discv5.Requirements.MsgField.RISCV64.headerExtent u) (Discv5.Requirements.MsgField.RISCV64.recordExtent (view p u) u (shape i.query)) read.1 read.2 ∧
        ∀ i < read.2, (view p u).readable (read.1 + BitVec.ofNat 64 i)) ∧
      (∀ observation ∈ ys, ∀ (fetch : Address × Nat), fetch ∈ observation.fetches →
        Span (Discv5.Requirements.MsgField.RISCV64.codeExtent u) fetch.1 fetch.2 ∧ ∀ i < fetch.2,
          (view p u).executable (fetch.1 + BitVec.ofNat 64 i))) :
      ChildSafety c .portField s (.portField (msg_field_5Events base) ys) t
  | portItem {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .item_uint) (sitePC base 54))
      (args : ItemArgs p l i.query 3 u)
      (data : Unchanged l (ramView p initial) (ramView p u))
      (entry : ItemUInt.RISCV64.Entry (copyPlacement p) u (childPC base .item_uint))
      (run : ItemUInt.RISCV64.Completed (copyPlacement p) (childPC base .item_uint) u t ys)
      (grants : ∀ e ∈ ys, ItemUInt.RISCV64.Granted (copyPlacement p) (childPC base .item_uint) u e) :
      ChildSafety c .portItem s (.portItem (item_uint_6Events base) ys) t
  | reserve {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .action) (sitePC base 62))
      (args : ActionArgs l u)
      (data : Supplied l i d (ramView p u))
      (entry : Action.RISCV64.Entry p d.capacity u (childPC base .action))
      (run : Action.RISCV64.Completed (childPC base .action) u t ys)
      (body : ∀ e ∈ ys.body, Action.RISCV64.BodyGranted p (childPC base .action) u e)
      (child : ∀ e ∈ ys.child, Action.RISCV64.ChildGranted p (childPC base .action) u e) :
      ChildSafety c .reserve s (.reserve (actionEvents base) ys) t
  | copyIP {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .copy) (sitePC base 78))
      (args : CopyArgs (baseAt l d 32) (addr l (ramView p s) (ipRoot l i.query)) (seen i).bytes.length u)
      (data : OnPong.start (ramView p s) (ipRoot l i.query) = OnPong.start (ramView p initial) (ipRoot l i.query))
      (entry : Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) u)
      (run : Copy.RISCV64.Call (childPC base .copy) u t ys)
      (fetch : ∀ event ∈ ys, ∀ g ∈ event.granules,
        Span (Copy.RISCV64.codeRegion (childPC base .copy)) g.1 g.2 ∧
        ∀ j, j < g.2 → (copyPlacement p).executable (g.1 + BitVec.ofNat 64 j))
      (reads : ∀ addr ∈ ys.filterMap Copy.RISCV64.Access.read,
        (Copy.RISCV64.input u).Contains addr ∧ (copyPlacement p).readable addr)
      (writes : ∀ addr ∈ ys.filterMap Copy.RISCV64.Access.write,
        (Copy.RISCV64.output u).Contains addr ∧ (copyPlacement p).writable addr) :
      ChildSafety c .copyIP s (.copyIP (copyEvents base) ys) t
  | copyId {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .copy) (sitePC base 82))
      (args : CopyArgs (baseAt l d 48) (l.scratch.base+176) 32 u)
      (entry : Copy.RISCV64.Entry (copyPlacement p) (childPC base .copy) u)
      (run : Copy.RISCV64.Call (childPC base .copy) u t ys)
      (fetch : ∀ event ∈ ys, ∀ g ∈ event.granules,
        Span (Copy.RISCV64.codeRegion (childPC base .copy)) g.1 g.2 ∧
        ∀ j, j < g.2 → (copyPlacement p).executable (g.1 + BitVec.ofNat 64 j))
      (reads : ∀ addr ∈ ys.filterMap Copy.RISCV64.Access.read,
        (Copy.RISCV64.input u).Contains addr ∧ (copyPlacement p).readable addr)
      (writes : ∀ addr ∈ ys.filterMap Copy.RISCV64.Access.write,
        (Copy.RISCV64.output u).Contains addr ∧ (copyPlacement p).writable addr) :
      ChildSafety c .copyId s (.copyId (copy_9Events base) ys) t
  | retire {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .request_end) (sitePC base 86))
      (args : EndArgs l (indexOf i) u)
      (entry : RequestEnd.RISCV64.Boundary (c.retire u))
      (run : RequestEnd.RISCV64.Execution (c.retire u) ys t)
      (race : RequestEnd.RISCV64.RaceFree (c.retire u) ys t)
      (effects : RequestEnd.RISCV64.Settlement (c.retire u) ys t) :
      ChildSafety c .retire s (.retire (request_endEvents base) ys) t
  | find {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .node_find) (sitePC base 89))
      (args : FindArgs l (indexOf i) u)
      (data : Searchable l i (indexOf i) (ramView p u))
      (entry : NodeFind.RISCV64.Entry p u (childPC base .node_find))
      (run : NodeFind.RISCV64.Completed (childPC base .node_find) u t ys)
      (grants : ∀ e ∈ ys, NodeFind.RISCV64.Granted p u (childPC base .node_find) e) :
      ChildSafety c .find s (.find (node_findEvents base) ys) t
  | request {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .request_start) (sitePC base 99))
      (args : RefreshArgs l (peerOf i) u)
      (entry : RequestStart.RISCV64.Boundary (c.request u))
      (run : RequestStart.RISCV64.Execution (c.request u) ys t)
      (race : RequestStart.RISCV64.RaceFree (c.request u) ys t)
      (effects : RequestStart.RISCV64.Settlement (c.request u) ys t) :
      ChildSafety c .request s (.request (request_startEvents base) ys) t

theorem children {op e} (h : Audit c op s e t) : ChildSafety c op s e t := by
  cases h with
  | body re => exact .body re
  | @seqField _ u _ ys call arg en run =>
    have safe := (links.field.memorySafety _ _ _ en).2 _ _ run
    exact .seqField call arg en run safe
  | @seqItem _ u _ ys call arg data en run =>
    have safe := (links.item.memorySafety _ _ _ _ _ en run).1
    exact .seqItem call arg data en run safe
  | @loadId _ u _ ys call arg en run =>
    have safe := (links.load.memorySafety _ _ _ _ _ _ en run).1
    exact .loadId call arg en run safe
  | @identify _ u _ ys call arg data en run =>
    have safe := (links.lookup.memorySafety _ _ _ _ _ en run).1
    exact .identify call arg data en run safe
  | @ipField _ u _ ys call arg en run =>
    have safe := (links.field.memorySafety _ _ _ en).2 _ _ run
    exact .ipField call arg en run safe
  | @portField _ u _ ys call arg en run =>
    have safe := (links.field.memorySafety _ _ _ en).2 _ _ run
    exact .portField call arg en run safe
  | @portItem _ u _ ys call arg data en run =>
    have safe := (links.item.memorySafety _ _ _ _ _ en run).1
    exact .portItem call arg data en run safe
  | @reserve _ u _ ys call arg data en run =>
    have safe := links.action.memorySafety _ _ _ _ _ _ en run
    exact .reserve call arg data en run safe.1 safe.2.1
  | @copyIP _ u _ ys call arg data en run =>
    have safe := links.copy.memorySafety _ _ _ _ _ en run
    exact .copyIP call arg data en run safe.1 safe.2.1 safe.2.2.1
  | @copyId _ u _ ys call arg en run =>
    have safe := links.copy.memorySafety _ _ _ _ _ en run
    exact .copyId call arg en run safe.1 safe.2.1 safe.2.2.1
  | @retire _ u _ ys call arg en run =>
    have race := links.finish.concurrency _ _ _ _ _ _ _ _ _ en ys t run
    have effects := links.finish.effects _ _ _ _ _ _ _ _ _ en ys t run
    exact .retire call arg en run race effects
  | @find _ u _ ys call arg data en run =>
    have safe := (links.find.memorySafety _ _ _ _ _ en run).1
    exact .find call arg data en run safe
  | @request _ u _ ys call arg en run =>
    have race := links.start.concurrency _ _ _ _ _ _ _ _ en ys t run
    have effects := links.start.effects _ _ _ _ _ _ _ _ en ys t run
    exact .request call arg en run race effects

end Discv5.OnPong.RISCV64
