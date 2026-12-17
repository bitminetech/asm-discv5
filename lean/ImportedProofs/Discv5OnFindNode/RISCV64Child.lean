import ImportedProofs.Discv5OnFindNode.RISCV64Permit
noncomputable section

namespace Discv5.OnFindNode.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver p base l i d code initial}

inductive ChildSafety (c : Driver p base l i d code initial) :
    OnFindNode.Op → Machine → Event → Machine → Prop where
  | body {s t part} (restore : part = .leave → (ramView p t) = (ramView p s)) :
      ChildSafety c (.body part) s (.body (localTrace base initial l i part)) t
  | field {s u t ys mid}
      (called : Handoff p base l code initial mid u (childPC base .msg_field) (sitePC base 17))
      (args : FieldArgs p l i.query u)
      (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p u) u (shape i.query))
      (run : Discv5.Requirements.MsgField.RISCV64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Discv5.Model.MsgField.RISCV64.Observation.data,
        read.2 = 8 ∧ Discv5.Model.MsgField.RISCV64.authorizes (Discv5.Requirements.MsgField.RISCV64.headerExtent u) (Discv5.Requirements.MsgField.RISCV64.recordExtent (view p u) u (shape i.query)) read.1 read.2 ∧
        ∀ i < read.2, (view p u).readable (read.1 + BitVec.ofNat 64 i)) ∧
      (∀ observation ∈ ys, ∀ (fetch : Address × Nat), fetch ∈ observation.fetches →
        Span (Discv5.Requirements.MsgField.RISCV64.codeExtent u) fetch.1 fetch.2 ∧ ∀ i < fetch.2,
          (view p u).executable (fetch.1 + BitVec.ofNat 64 i))) :
      ChildSafety c .field s (.field (msg_fieldEvents base) ys) t
  | item {s u t j z ys mid}
      (called : Handoff p base l code initial mid u (childPC base .item_uint) (sitePC base 40))
      (args : ItemArgs p l (location l i.query j) z u)
      (child : OnFindNode.Child i.query j z)
      (stable : Preserved l (ramView p initial) (ramView p u))
      (entry : ItemUInt.RISCV64.Entry (ReqidOut.RISCV64.layout p) u (childPC base .item_uint))
      (run : ItemUInt.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .item_uint) u t ys)
      (grants : ∀ e ∈ ys, ItemUInt.RISCV64.Granted (ReqidOut.RISCV64.layout p) (childPC base .item_uint) u e) :
      ChildSafety c (.item j z) s (.item (itemAddressTrace base (num j) (origin l i.query) ++ item_uintEvents base) ys) t
  | distance {s u t j ys mid}
      (called : Handoff p base l code initial mid u (childPC base .log_distance) (sitePC base 99))
      (args : LogArgs p l i j u)
      (entry : LogDistance.RISCV64.Entry (view p u) u (childPC base .log_distance))
      (run : LogDistance.RISCV64.Completed (childPC base .log_distance) u t ys)
      (grants : ∀ e ∈ ys, LogDistance.RISCV64.Granted (view p u) (childPC base .log_distance) u e) :
      ChildSafety c (.distance j) s (.distance (localIdentityTrace base l.scratch.base ++ log_distanceEvents base) ys) t
  | measure {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .nodes_pack) (sitePC base 116))
      (args : PackArgs l d (measure l i) 0 p u)
      (entry : NodesPack.RISCV64.Boundary (childPC base .nodes_pack) c.measure u 0)
      (run : NodesPack.RISCV64.Execution (childPC base .nodes_pack) c.measure u 0 ys t)
      (race : NodesPack.RISCV64.RaceFree (childPC base .nodes_pack) c.measure u 0 ys t)
      (effects : NodesPack.Settlement l (NodesPack.orders 0 (measure l i) d) (ramView p u) (ramView p t) ∧
        NodesPack.Chain (NodesPack.RISCV64.ChildSafety (childPC base .nodes_pack) c.measure) (NodesPack.script 0 (measure l i)) u ys t) :
      ChildSafety c .measure s (.measure (nodes_packEvents base) ys) t
  | send {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .nodes_pack) (sitePC base 121))
      (args : PackArgs l d (response l i) 1 p u)
      (stable : Preserved l (ramView p initial) (ramView p u))
      (entry : NodesPack.RISCV64.Boundary (childPC base .nodes_pack) c.send u 1)
      (run : NodesPack.RISCV64.Execution (childPC base .nodes_pack) c.send u 1 ys t)
      (race : NodesPack.RISCV64.RaceFree (childPC base .nodes_pack) c.send u 1 ys t)
      (effects : NodesPack.Settlement l (NodesPack.orders 1 (response l i) d) (ramView p u) (ramView p t) ∧
        NodesPack.Chain (NodesPack.RISCV64.ChildSafety (childPC base .nodes_pack) c.send) (NodesPack.script 1 (response l i)) u ys t) :
      ChildSafety c .send s (.send (nodes_pack_4Events base) ys) t

theorem children {op e} (h : Audit c op s e t) : ChildSafety c op s e t := by
  cases h with
  | body re => exact .body re
  | field call args en run =>
    have safe := (links.field.memorySafety _ _ _ en).2 _ _ run
    exact .field call args en run safe
  | item call args child stable en run =>
    have safe := (links.item.memorySafety _ _ _ _ _ en run).1
    exact .item call args child stable en run safe
  | distance call args en run =>
    have safe := (links.distance.memorySafety _ _ _ _ _ en run).1
    exact .distance call args en run safe
  | @measure _ u _ ys call args en run =>
    have race := links.pack.concurrency p (childPC base .nodes_pack) l d _ (borrow l code) c.measure u 0 en ys t run
    have effects := links.pack.effects p (childPC base .nodes_pack) l d _ (borrow l code) c.measure u 0 en ys t run
    exact .measure call args en run race effects
  | @send _ u _ ys call args stable en run =>
    have race := links.pack.concurrency p (childPC base .nodes_pack) l d _ (borrow l code) c.send u 1 en ys t run
    have effects := links.pack.effects p (childPC base .nodes_pack) l d _ (borrow l code) c.send u 1 en ys t run
    exact .send call args stable en run race effects

end Discv5.OnFindNode.RISCV64
