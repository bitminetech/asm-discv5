import ImportedProofs.Discv5OnFindNode.ARM64Permit
namespace Discv5.OnFindNode.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}

variable {c : Driver l i d code initial}

inductive ChildSafety (c : Driver l i d code initial) :
    OnFindNode.Op → State → Event → State → Prop where
  | body {s t part} (restore : part = .leave → t.mem = s.mem) :
      ChildSafety c (.body part) s (.body (localTrace initial l i part)) t
  | field {s u t ys mid}
      (called : Handoff l code initial mid u (childPC initial.pc .msg_field) (sitePC initial.pc 10))
      (args : FieldArgs l i.query u)
      (entry : Discv5.Requirements.MsgField.ARM64.Entry u (shape i.query))
      (run : Discv5.Requirements.MsgField.ARM64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Prod.snd, Discv5.Requirements.MsgField.ARM64.ReadAllowed u (shape i.query) read) ∧
      (∀ event ∈ ys, u.mem.canExec event.1 4 = true ∧
        ∀ i < 4, (Discv5.Requirements.MsgField.ARM64.codeExtent u).Contains (event.1 + BitVec.ofNat 64 i))) :
      ChildSafety c .field s (.field (msg_fieldEvents initial.pc) ys) t
  | item {s u t j z ys mid}
      (called : Handoff l code initial mid u (childPC initial.pc .item_uint) (sitePC initial.pc 32))
      (args : ItemArgs l (location l i.query j) z u)
      (child : OnFindNode.Child i.query j z)
      (stable : Preserved l initial.mem u.mem)
      (entry : ItemUInt.ARM64.Entry u)
      (run : ItemUInt.ARM64.Completed u t ys)
      (grants : ∀ e ∈ ys, ItemUInt.ARM64.Granted u e) :
      ChildSafety c (.item j z) s (.item (itemAddressTrace initial.pc (location l i.query j+24#64) ++ item_uintEvents initial.pc) ys) t
  | distance {s u t j ys mid}
      (called : Handoff l code initial mid u (childPC initial.pc .log_distance) (sitePC initial.pc 81))
      (args : LogArgs l i j u)
      (entry : LogDistance.ARM64.Entry u)
      (run : LogDistance.ARM64.Completed u t ys)
      (grants : ∀ e ∈ ys, LogDistance.ARM64.Granted u e) :
      ChildSafety c (.distance j) s (.distance (localIdentityTrace initial.pc (l.scratch.base+8#64) ++ log_distanceEvents initial.pc) ys) t
  | measure {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .nodes_pack) (sitePC initial.pc 96))
      (args : PackArgs l d (measure l i) 0 u)
      (entry : NodesPack.ARM64.Boundary c.measure u 0)
      (run : NodesPack.ARM64.Execution c.measure u 0 ys t)
      (race : NodesPack.ARM64.RaceFree c.measure u 0 ys t)
      (effects : NodesPack.Settlement l (NodesPack.orders 0 (measure l i) d) u.mem t.mem ∧
        NodesPack.Chain (NodesPack.ARM64.ChildSafety c.measure) (NodesPack.script 0 (measure l i)) u ys t) :
      ChildSafety c .measure s (.measure (nodes_packEvents initial.pc) ys) t
  | send {s u t ys}
      (called : Handoff l code initial s u (childPC initial.pc .nodes_pack) (sitePC initial.pc 101))
      (args : PackArgs l d (response l i) 1 u)
      (stable : Preserved l initial.mem u.mem)
      (entry : NodesPack.ARM64.Boundary c.send u 1)
      (run : NodesPack.ARM64.Execution c.send u 1 ys t)
      (race : NodesPack.ARM64.RaceFree c.send u 1 ys t)
      (effects : NodesPack.Settlement l (NodesPack.orders 1 (response l i) d) u.mem t.mem ∧
        NodesPack.Chain (NodesPack.ARM64.ChildSafety c.send) (NodesPack.script 1 (response l i)) u ys t) :
      ChildSafety c .send s (.send (nodes_pack_4Events initial.pc) ys) t

theorem children {op e} (h : Audit c op s e t) : ChildSafety c op s e t := by
  cases h with
  | body re => exact .body re
  | field call args en run =>
    have safe := (links.field.memorySafety _ _ en).2 _ _ run
    exact .field call args en run safe
  | item call args child stable en run =>
    have safe := (links.item.memorySafety _ _ _ en run).1
    exact .item call args child stable en run safe
  | distance call args en run =>
    have safe := (links.distance.memorySafety _ _ _ en run).1
    exact .distance call args en run safe
  | @measure _ u _ ys call args en run =>
    have race := links.pack.concurrency l d _ (borrow l code) c.measure u 0 en ys t run
    have effects := links.pack.effects l d _ (borrow l code) c.measure u 0 en ys t run
    exact .measure call args en run race effects
  | @send _ u _ ys call args stable en run =>
    have race := links.pack.concurrency l d _ (borrow l code) c.send u 1 en ys t run
    have effects := links.pack.effects l d _ (borrow l code) c.send u 1 en ys t run
    exact .send call args stable en run race effects

end Discv5.OnFindNode.ARM64
