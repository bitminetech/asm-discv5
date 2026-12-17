import ImportedProofs.Discv5OnFindNode.X86_64Stream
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

inductive Audit (auth : MsgFinish.X86_64.Authority) (c : Driver l i d code initial) :
    OnFindNode.Op → Cpu → Event → Cpu → Prop where
  | body {s t part} (restore : part = .leave → (byteView t.mem) = (byteView s.mem)) :
      Audit auth c (.body part) s (.body (localTrace initial l i part)) t
  | field {s u t ys mid}
      (called : Handoff l code initial mid u (childPC initial.rip .msg_field) (sitePC initial.rip 10))
      (args : FieldArgs l i.query u)
      (entry : Discv5.Requirements.MsgField.X86_64.Entry (fieldAuthority auth) u (shape i.query))
      (run : Discv5.Requirements.MsgField.X86_64.Completed u t ys) :
      Audit auth c .field s (.field (msg_fieldEvents initial.rip (top l)) ys) t
  | item {s u t j z ys mid}
      (called : Handoff l code initial mid u (childPC initial.rip .item_uint) (sitePC initial.rip 31))
      (args : ItemArgs l (location l i.query j) z u)
      (child : OnFindNode.Child i.query j z)
      (stable : Preserved l (byteView initial.mem) (byteView u.mem))
      (entry : ItemUInt.X86_64.Entry (itemAuthority auth) u)
      (run : ItemUInt.X86_64.Completed u t ys) :
      Audit auth c (.item j z) s (.item (itemAddressTrace initial.rip (location l i.query j+24#64) ++ item_uintEvents initial.rip (top l)) ys) t
  | distance {s u t j ys mid}
      (called : Handoff l code initial mid u (childPC initial.rip .log_distance) (sitePC initial.rip 74))
      (args : LogArgs l i j u)
      (entry : LogDistance.X86_64.Entry (logAuthority auth) u)
      (run : LogDistance.X86_64.Completed u t ys) :
      Audit auth c (.distance j) s (.distance (localIdentityTrace initial.rip (l.scratch.base+8#64) ++ log_distanceEvents initial.rip (top l)) ys) t
  | measure {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .nodes_pack) (sitePC initial.rip 87))
      (args : PackArgs l d (measure l i) 0 u)
      (entry : NodesPack.X86_64.Boundary auth c.measure u 0)
      (run : NodesPack.X86_64.Execution c.measure u 0 ys t) :
      Audit auth c .measure s (.measure (nodes_packEvents initial.rip (top l)) ys) t
  | send {s u t ys}
      (called : Handoff l code initial s u (childPC initial.rip .nodes_pack) (sitePC initial.rip 92))
      (args : PackArgs l d (response l i) 1 u)
      (stable : Preserved l (byteView initial.mem) (byteView u.mem))
      (entry : NodesPack.X86_64.Boundary auth c.send u 1)
      (run : NodesPack.X86_64.Execution c.send u 1 ys t) :
      Audit auth c .send s (.send (nodes_pack_4Events initial.rip (top l)) ys) t

variable {c : Driver l i d code initial}

theorem local_step {part : Local} {post : Cpu → Prop}
    (path : Replay initial.rip (continuation initial) s (localTrace initial l i part) t)
    (restore : part = .leave → (byteView t.mem) = (byteView s.mem))
    (done : post t) :
    Total (Step c) (Audit auth c) (.body part) s post := by
  refine Total.single (Step.body path rfl) ?_ (.body restore) done
  intro e u other
  cases other with
  | body alt length =>
    obtain ⟨rfl,rfl⟩ := alt.segment_unique path length
    exact ⟨rfl,rfl⟩

end Discv5.OnFindNode.X86_64
