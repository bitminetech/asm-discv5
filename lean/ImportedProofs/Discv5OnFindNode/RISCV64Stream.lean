import ImportedProofs.Discv5OnFindNode.RISCV64Invariant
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

structure Driver (p : Placement) (base : Address) (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Machine) where
  measure : NodesPack.RISCV64.Driver p l (borrow l code) (measure l i) d
  send : NodesPack.RISCV64.Driver p l (borrow l code) (response l i) d

inductive Event where
  | body (xs : List Access)
  | field (xs : List Access) (ys : List Discv5.Model.MsgField.RISCV64.Observation)
  | item (xs : List Access) (ys : List ItemUInt.RISCV64.Access)
  | distance (xs : List Access) (ys : List LogDistance.RISCV64.Access)
  | measure (xs : List Access) (ys : List NodesPack.RISCV64.Event)
  | send (xs : List Access) (ys : List NodesPack.RISCV64.Event)

def localTrace (base : Address) (initial : Machine) (l : Layout) (i : Input) : Local → List Access
  | .enter => startTrace base initial
  | .present => msg_fieldResultTrace base
  | .kind => readKindTrace base (field l i.query) ++
      kindTrace base
  | .parse => listOriginTrace base l.scratch.base ++
      listBoundsTrace base (field l i.query)
  | .inspect => itemsTrace base
  | .decode => item_uintResultTrace base
  | .range => takeValueTrace base ++
      tooFarTrace base
  | .capacity n => if n = 16 then distanceRoomTrace base else
      distanceRoomTrace base ++ beginUniqueTrace base
  | .probe _ => duplicateEndTrace base
  | .compare n => priorDistanceTrace base (num n) (l.scratch.base+13280#64) ++
      duplicateTrace base
  | .advance => skipPriorTrace base
  | .insert n => appendAddressTrace base ++
      putDistanceTrace base (distances l n) ++
      addedDistanceTrace base
  | .beginSelect => beginSelectTrace base
  | .results => resultsTrace base
  | .room => resultRoomTrace base
  | .next n => nextDistanceTrace base l.scratch.base (num n) ++
      remoteNodeTrace base
  | .self n => selfAddressTrace base ++
      putSelfTrace base (selectorAt l n) ++
      addedSelfTrace base
  | .remote => beginMembersTrace base l.scratch.base
  | .slotRoom => slotRoomTrace base
  | .marker j => markerTrace base (memberAt l j)
  | .live j => inactiveTrace base (memberAt l j)
  | .matchId => mismatchTrace base
  | .put n => memberAddressTrace base ++
      putMemberTrace base (selectorAt l n) ++
      addedMemberTrace base
  | .step => stepTrace base
  | .done => endMembersTrace base
  | .leave => exitTrace initial base

inductive Step (c : Driver p base l i d code initial) : OnFindNode.Op → Machine → Event → Machine → Prop where
  | body {s t part xs}
      (path : BodyReplay base (link initial) s xs t)
      (len : xs.length = (localTrace base initial l i part).length) :
      Step c (.body part) s (.body xs) t
  | field {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (msg_fieldEvents base).length)
      (child : Discv5.Requirements.MsgField.RISCV64.Completed u t ys) :
      Step c .field s (.field xs ys) t
  | item {s u t j z xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (itemAddressTrace base (num j) (origin l i.query) ++ item_uintEvents base).length)
      (child : ItemUInt.RISCV64.Completed (ReqidOut.RISCV64.layout p) (childPC base .item_uint) u t ys) :
      Step c (.item j z) s (.item xs ys) t
  | distance {s u t j xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (localIdentityTrace base l.scratch.base ++ log_distanceEvents base).length)
      (child : LogDistance.RISCV64.Completed (childPC base .log_distance) u t ys) :
      Step c (.distance j) s (.distance xs ys) t
  | measure {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (nodes_packEvents base).length)
      (child : NodesPack.RISCV64.Execution (childPC base .nodes_pack) c.measure u 0 ys t) :
      Step c .measure s (.measure xs ys) t
  | send {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (nodes_pack_4Events base).length)
      (child : NodesPack.RISCV64.Execution (childPC base .nodes_pack) c.send u 1 ys t) :
      Step c .send s (.send xs ys) t

def Execution (c : Driver p base l i d code initial) := Chain (Step c) (route i) initial

def Reached (c : Driver p base l i d code initial) := RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.OnFindNode.RISCV64
