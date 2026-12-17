import ImportedProofs.Discv5OnFindNode.X86_64Invariant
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

structure Driver (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Cpu) where
  measure : NodesPack.X86_64.Driver l (borrow l code) (measure l i) d
  send : NodesPack.X86_64.Driver l (borrow l code) (response l i) d

inductive Event where
  | body (xs : List Access)
  | field (xs : List Access) (ys : List Discv5.Model.MsgField.X86_64.Observation)
  | item (xs : List Access) (ys : List ItemUInt.X86_64.Access)
  | distance (xs : List Access) (ys : List LogDistance.X86_64.Access)
  | measure (xs : List Access) (ys : List NodesPack.X86_64.Event)
  | send (xs : List Access) (ys : List NodesPack.X86_64.Event)

def localTrace (initial : Cpu) (l : Layout) (i : Input) : Local → List Access
  | .enter => startTrace initial
  | .present => msg_fieldResultTrace initial.rip
  | .kind => kindTrace initial.rip (field l i.query)
  | .parse => listOriginTrace initial.rip (header l+8#64) ++
      listBoundsTrace initial.rip (field l i.query+24#64)
  | .inspect => itemsTrace initial.rip
  | .decode => item_uintResultTrace initial.rip
  | .range => tooFarTrace initial.rip
  | .capacity n => if n = 16 then distanceRoomTrace initial.rip else
      distanceRoomTrace initial.rip ++ beginUniqueTrace initial.rip
  | .probe _ => duplicateEndTrace initial.rip
  | .compare n => duplicateTrace initial.rip (distances l n)
  | .advance => skipPriorTrace initial.rip
  | .insert n => putDistanceTrace initial.rip (distances l n) ++
      addedDistanceTrace initial.rip
  | .beginSelect => beginSelectTrace initial.rip
  | .results => resultsTrace initial.rip
  | .room => resultRoomTrace initial.rip
  | .next n => nextDistanceTrace initial.rip (distances l n) ++
      stashDistanceTrace initial.rip (top l) ++
      remoteNodeTrace initial.rip
  | .self n => putSelfTrace initial.rip (selectorAt l n) ++
      addedSelfTrace initial.rip
  | .remote => beginMembersTrace initial.rip (l.scratch.base+8#64)
  | .slotRoom => slotRoomTrace initial.rip
  | .marker j => markerTrace initial.rip (memberAt l j)
  | .live j => inactiveTrace initial.rip (memberAt l j)
  | .matchId => mismatchTrace initial.rip (top l)
  | .put n => putMemberTrace initial.rip (selectorAt l n) ++
      addedMemberTrace initial.rip
  | .step => stepTrace initial.rip
  | .done => endMembersTrace initial.rip
  | .leave => finishTrace initial

inductive Step (c : Driver l i d code initial) : OnFindNode.Op → Cpu → Event → Cpu → Prop where
  | body {s t part xs}
      (path : Replay initial.rip (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l i part).length) :
      Step c (.body part) s (.body xs) t
  | field {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (msg_fieldEvents initial.rip (top l)).length)
      (child : Discv5.Requirements.MsgField.X86_64.Completed u t ys) :
      Step c .field s (.field xs ys) t
  | item {s u t j z xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (itemAddressTrace initial.rip (location l i.query j+24#64) ++ item_uintEvents initial.rip (top l)).length)
      (child : ItemUInt.X86_64.Completed u t ys) :
      Step c (.item j z) s (.item xs ys) t
  | distance {s u t j xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (localIdentityTrace initial.rip (l.scratch.base+8#64) ++ log_distanceEvents initial.rip (top l)).length)
      (child : LogDistance.X86_64.Completed u t ys) :
      Step c (.distance j) s (.distance xs ys) t
  | measure {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (nodes_packEvents initial.rip (top l)).length)
      (child : NodesPack.X86_64.Execution c.measure u 0 ys t) :
      Step c .measure s (.measure xs ys) t
  | send {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (nodes_pack_4Events initial.rip (top l)).length)
      (child : NodesPack.X86_64.Execution c.send u 1 ys t) :
      Step c .send s (.send xs ys) t

def Execution (c : Driver l i d code initial) := Chain (Step c) (route i) initial

def Reached (c : Driver l i d code initial) := RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.OnFindNode.X86_64
