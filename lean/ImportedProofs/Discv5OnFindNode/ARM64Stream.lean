import ImportedProofs.Discv5OnFindNode.ARM64Invariant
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

structure Driver (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : State) where
  measure : NodesPack.ARM64.Driver l (borrow l code) (measure l i) d
  send : NodesPack.ARM64.Driver l (borrow l code) (response l i) d

inductive Event where
  | body (xs : List Access)
  | field (xs : List Access) (ys : List Discv5.Model.MsgField.ARM64.Observation)
  | item (xs : List Access) (ys : List ItemUInt.ARM64.Access)
  | distance (xs : List Access) (ys : List LogDistance.ARM64.Access)
  | measure (xs : List Access) (ys : List NodesPack.ARM64.Event)
  | send (xs : List Access) (ys : List NodesPack.ARM64.Event)

def localTrace (initial : State) (l : Layout) (i : Input) : Local → List Access
  | .enter => startTrace initial
  | .present => msg_fieldResultTrace initial.pc
  | .kind => readKindTrace initial.pc (field l i.query) ++
      kindTrace initial.pc
  | .parse => listOriginTrace initial.pc (header l+8#64) ++
      listBoundsTrace initial.pc (field l i.query+24#64)
  | .inspect => itemsTrace initial.pc
  | .decode => item_uintResultTrace initial.pc
  | .range => takeValueTrace initial.pc ++
      tooFarTrace initial.pc
  | .capacity n => if n = 16 then distanceRoomTrace initial.pc else
      distanceRoomTrace initial.pc ++ beginUniqueTrace initial.pc
  | .probe _ => duplicateEndTrace initial.pc
  | .compare n => priorDistanceTrace initial.pc (distances l n) ++
      duplicateTrace initial.pc
  | .advance => skipPriorTrace initial.pc
  | .insert n => putDistanceTrace initial.pc (distances l n) ++
      addedDistanceTrace initial.pc
  | .beginSelect => beginSelectTrace initial.pc
  | .results => resultsTrace initial.pc
  | .room => resultRoomTrace initial.pc
  | .next n => nextDistanceTrace initial.pc (distances l n) ++
      remoteNodeTrace initial.pc
  | .self n => selfAddressTrace initial.pc ++
      putSelfTrace initial.pc (selectorAt l n) ++
      addedSelfTrace initial.pc
  | .remote => beginMembersTrace initial.pc (l.scratch.base+8#64)
  | .slotRoom => slotRoomTrace initial.pc
  | .marker j => markerTrace initial.pc (memberAt l j)
  | .live j => inactiveTrace initial.pc (memberAt l j)
  | .matchId => mismatchTrace initial.pc
  | .put n => memberAddressTrace initial.pc ++
      putMemberTrace initial.pc (selectorAt l n) ++
      addedMemberTrace initial.pc
  | .step => stepTrace initial.pc
  | .done => endMembersTrace initial.pc
  | .leave => finishTrace initial

inductive Step (c : Driver l i d code initial) : OnFindNode.Op → State → Event → State → Prop where
  | body {s t part xs}
      (path : Replay initial.pc (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l i part).length) :
      Step c (.body part) s (.body xs) t
  | field {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (msg_fieldEvents initial.pc).length)
      (child : Discv5.Requirements.MsgField.ARM64.Completed u t ys) :
      Step c .field s (.field xs ys) t
  | item {s u t j z xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (itemAddressTrace initial.pc (location l i.query j+24#64) ++ item_uintEvents initial.pc).length)
      (child : ItemUInt.ARM64.Completed u t ys) :
      Step c (.item j z) s (.item xs ys) t
  | distance {s u t j xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (localIdentityTrace initial.pc (l.scratch.base+8#64) ++ log_distanceEvents initial.pc).length)
      (child : LogDistance.ARM64.Completed u t ys) :
      Step c (.distance j) s (.distance xs ys) t
  | measure {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (nodes_packEvents initial.pc).length)
      (child : NodesPack.ARM64.Execution c.measure u 0 ys t) :
      Step c .measure s (.measure xs ys) t
  | send {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (nodes_pack_4Events initial.pc).length)
      (child : NodesPack.ARM64.Execution c.send u 1 ys t) :
      Step c .send s (.send xs ys) t

def Execution (c : Driver l i d code initial) := Chain (Step c) (route i) initial

def Reached (c : Driver l i d code initial) := RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.OnFindNode.ARM64
