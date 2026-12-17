import ImportedProofs.Discv5OnFindNode.X86_64Permit
namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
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

open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)

variable {ds : List Nat} {ys : List Selector} {v : Word} {z : Item} {dist : Nat}
variable {auth : MsgFinish.X86_64.Authority}

variable {c : Driver l i d code initial}

inductive ChildSafety (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) :
    OnFindNode.Op → Cpu → Event → Cpu → Prop where
  | body {s t part} (restore : part = .leave → (byteView t.mem) = (byteView s.mem)) :
      ChildSafety auth c (.body part) s (.body (localTrace initial l i part)) t
  | field {s u t ys mid}
      (called : Handoff l code initial mid u (childPC initial.rip .msg_field) (sitePC initial.rip 10))
      (args : FieldArgs l i.query u)
      (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) u (shape i.query))
      (run : Discv5.Requirements.MsgField.X86_64.Completed u t ys)
      (grants : (∀ read ∈ ys.filterMap Prod.snd, Discv5.Requirements.MsgField.X86_64.ReadAllowed (fieldAuthority auth) u (shape i.query) read) ∧
      (∀ event ∈ ys, ∃ site : Fin 16, event.1 = Discv5.Model.MsgField.X86_64.sitePC u.rip site ∧
        ∀ i < (Discv5.Model.MsgField.X86_64.instructionAt site).len, (Discv5.Requirements.MsgField.X86_64.codeExtent u).Contains (event.1 + BitVec.ofNat 64 i) ∧
          (fieldAuthority auth).exec (event.1 + BitVec.ofNat 64 i) ∧ canonical (event.1 + BitVec.ofNat 64 i) = true)) :
      ChildSafety auth c .field s (.field (msg_fieldEvents initial.rip (top l)) ys) t
  | item {s u t j z ys mid}
      (called : Handoff l code initial mid u (childPC initial.rip .item_uint) (sitePC initial.rip 31))
      (args : ItemArgs l (location l i.query j) z u)
      (child : OnFindNode.Child i.query j z)
      (stable : Preserved l (byteView initial.mem) (byteView u.mem))
      (entry : ItemUInt.X86_64.Entry (itemAuthority auth) u)
      (run : ItemUInt.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, ItemUInt.X86_64.Granted (itemAuthority auth) u e) :
      ChildSafety auth c (.item j z) s (.item (itemAddressTrace initial.rip (location l i.query j+24#64) ++ item_uintEvents initial.rip (top l)) ys) t
  | distance {s u t j ys mid}
      (called : Handoff l code initial mid u (childPC initial.rip .log_distance) (sitePC initial.rip 74))
      (args : LogArgs l i j u)
      (entry : LogDistance.X86_64.Entry (logAuthority auth) u)
      (run : LogDistance.X86_64.Completed u t ys)
      (grants : ∀ e ∈ ys, LogDistance.X86_64.Granted (logAuthority auth) u e) :
      ChildSafety auth c (.distance j) s (.distance (localIdentityTrace initial.rip (l.scratch.base+8#64) ++ log_distanceEvents initial.rip (top l)) ys) t
  | measure {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .nodes_pack) (sitePC initial.rip 87))
      (args : PackArgs l d (measure l i) 0 u)
      (entry : NodesPack.X86_64.Boundary auth c.measure u 0)
      (run : NodesPack.X86_64.Execution c.measure u 0 ys t)
      (race : NodesPack.X86_64.RaceFree auth c.measure u 0 ys t)
      (effects : NodesPack.Settlement l (NodesPack.orders 0 (measure l i) d) (byteView u.mem) (byteView t.mem) ∧
        NodesPack.Chain (NodesPack.X86_64.ChildSafety auth c.measure) (NodesPack.script 0 (measure l i)) u ys t) :
      ChildSafety auth c .measure s (.measure (nodes_packEvents initial.rip (top l)) ys) t
  | send {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .nodes_pack) (sitePC initial.rip 92))
      (args : PackArgs l d (response l i) 1 u)
      (stable : Preserved l (byteView initial.mem) (byteView u.mem))
      (entry : NodesPack.X86_64.Boundary auth c.send u 1)
      (run : NodesPack.X86_64.Execution c.send u 1 ys t)
      (race : NodesPack.X86_64.RaceFree auth c.send u 1 ys t)
      (effects : NodesPack.Settlement l (NodesPack.orders 1 (response l i) d) (byteView u.mem) (byteView t.mem) ∧
        NodesPack.Chain (NodesPack.X86_64.ChildSafety auth c.send) (NodesPack.script 1 (response l i)) u ys t) :
      ChildSafety auth c .send s (.send (nodes_pack_4Events initial.rip (top l)) ys) t

theorem children {op e} (h : Audit auth c op s e t) : ChildSafety auth c op s e t := by
  cases h with
  | body re => exact .body re
  | field call args en run =>
    have safe := (links.field.memorySafety _ _ _ en).2 _ _ run
    exact .field call args en run safe
  | item call args child stable en run =>
    have safe := (links.item.memorySafety _ _ _ _ en run).1
    exact .item call args child stable en run safe
  | distance call args en run =>
    have safe := (links.distance.memorySafety _ _ _ _ en run).1
    exact .distance call args en run safe
  | @measure _ u _ ys call args en run =>
    have race := links.pack.concurrency auth l d _ (borrow l code) c.measure u 0 en ys t run
    have effects := links.pack.effects auth l d _ (borrow l code) c.measure u 0 en ys t run
    exact .measure call args en run race effects
  | @send _ u _ ys call args stable en run =>
    have race := links.pack.concurrency auth l d _ (borrow l code) c.send u 1 en ys t run
    have effects := links.pack.effects auth l d _ (borrow l code) c.send u 1 en ys t run
    exact .send call args stable en run race effects

end Discv5.OnFindNode.X86_64
