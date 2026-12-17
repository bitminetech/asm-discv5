import ImportedProofs.Discv5OnFindNode.RISCV64Stream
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

inductive Audit (c : Driver p base l i d code initial) :
    OnFindNode.Op → Machine → Event → Machine → Prop where
  | body {s t part} (restore : part = .leave → (ramView p t) = (ramView p s)) :
      Audit c (.body part) s (.body (localTrace base initial l i part)) t
  | field {s u t ys mid}
      (called : Handoff p base l code initial mid u (childPC base .msg_field) (sitePC base 17))
      (args : FieldArgs p l i.query u)
      (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p u) u (shape i.query))
      (run : Discv5.Requirements.MsgField.RISCV64.Completed u t ys) :
      Audit c .field s (.field (msg_fieldEvents base) ys) t
  | item {s u t j z ys mid}
      (called : Handoff p base l code initial mid u (childPC base .item_uint) (sitePC base 40))
      (args : ItemArgs p l (location l i.query j) z u)
      (child : OnFindNode.Child i.query j z)
      (stable : Preserved l (ramView p initial) (ramView p u))
      (entry : ItemUInt.RISCV64.Entry (ReqidOut.RISCV64.layout p) u (childPC base .item_uint))
      (run : ItemUInt.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .item_uint) u t ys) :
      Audit c (.item j z) s (.item (itemAddressTrace base (num j) (origin l i.query) ++ item_uintEvents base) ys) t
  | distance {s u t j ys mid}
      (called : Handoff p base l code initial mid u (childPC base .log_distance) (sitePC base 99))
      (args : LogArgs p l i j u)
      (entry : LogDistance.RISCV64.Entry (view p u) u (childPC base .log_distance))
      (run : LogDistance.RISCV64.Completed (childPC base .log_distance) u t ys) :
      Audit c (.distance j) s (.distance (localIdentityTrace base l.scratch.base ++ log_distanceEvents base) ys) t
  | measure {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .nodes_pack) (sitePC base 116))
      (args : PackArgs l d (measure l i) 0 p u)
      (entry : NodesPack.RISCV64.Boundary (childPC base .nodes_pack) c.measure u 0)
      (run : NodesPack.RISCV64.Execution (childPC base .nodes_pack) c.measure u 0 ys t) :
      Audit c .measure s (.measure (nodes_packEvents base) ys) t
  | send {s u t ys}
      (called : Handoff p base l code initial s u (childPC base .nodes_pack) (sitePC base 121))
      (args : PackArgs l d (response l i) 1 p u)
      (stable : Preserved l (ramView p initial) (ramView p u))
      (entry : NodesPack.RISCV64.Boundary (childPC base .nodes_pack) c.send u 1)
      (run : NodesPack.RISCV64.Execution (childPC base .nodes_pack) c.send u 1 ys t) :
      Audit c .send s (.send (nodes_pack_4Events base) ys) t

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

end Discv5.OnFindNode.RISCV64
