import ImportedProofs.Discv5OnPong.Facts
import ImportedProofs.Discv5OnPong.ARM64RefreshEntry
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

structure Driver (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : State) where
  retire : ∀ u, RequestEnd.ARM64.Driver l (ending l i (after i d) (indexOf i)) (fun _ => after i d) (after i d) (borrow l code) u
  request : ∀ u, RequestStart.ARM64.Driver (sendLayout l) (after i d) (ask l (peerOf i)) (borrow l code) u

inductive Event where
  | body (xs : List Access)
  | seqField (xs : List Access) (ys : List Discv5.Model.MsgField.ARM64.Observation)
  | seqItem (xs : List Access) (ys : List ItemUInt.ARM64.Access)
  | loadId (xs : List Access) (ys : List LoadBE.ARM64.Access)
  | identify (xs : List Access) (ys : List RequestMatch.ARM64.Access)
  | ipField (xs : List Access) (ys : List Discv5.Model.MsgField.ARM64.Observation)
  | portField (xs : List Access) (ys : List Discv5.Model.MsgField.ARM64.Observation)
  | portItem (xs : List Access) (ys : List ItemUInt.ARM64.Access)
  | reserve (xs : List Access) (ys : Action.ARM64.Transcript)
  | copyIP (xs : List Access) (ys : List Copy.ARM64.Observation)
  | copyId (xs : List Access) (ys : List Copy.ARM64.Observation)
  | retire (xs : List Access) (ys : List RequestEnd.ARM64.Event)
  | find (xs : List Access) (ys : List NodeFind.ARM64.Access)
  | request (xs : List Access) (ys : List RequestStart.ARM64.Event)

def localTrace (initial : State) (l : Layout) (i : Input) (d : SendMessage.Input) :
    Local → List Access
  | .enter => startTrace initial ++
      setupEvents initial.pc
  | .idSize => readSizeTrace initial.pc (l.scratch.base+72#64) ++
      idSizeTrace initial.pc
  | .seqTest => item_uintResultTrace initial.pc
  | .saveSeq => takeSeqTrace initial.pc
  | .matchTest => request_matchResultTrace initial.pc
  | .saveRequest => takeRequestTrace initial.pc
  | .ipTest => msg_field_4ResultTrace initial.pc
  | .ipKind => readKindTrace initial.pc (ipRoot l i.query) ++
      kindTrace initial.pc
  | .four => readSizeIPTrace initial.pc ((ipRoot l i.query)+16#64) ++
      ipv4Trace initial.pc
  | .sixteen => ipv6Trace initial.pc
  | .portTest => item_uint_6ResultTrace initial.pc
  | .portBound => takePortTrace initial.pc ++
      badPortTrace initial.pc
  | .room => actionResultTrace initial.pc
  | .writePort => takeActionTrace initial.pc ++
      portWriteTrace initial.pc (baseAt l d 16)
  | .version => versionsTrace initial.pc ++
      familyTrace initial.pc ++
      versionWriteTrace initial.pc (baseAt l d 24)
  | .payload => ipStartTrace initial.pc ++
      readOffsetTrace initial.pc ((ipRoot l i.query)+8#64) ++
      ipOriginTrace initial.pc
  | .findTest => node_findResultTrace initial.pc
  | .compare => selectPeerTrace initial.pc ((member l (peerOf i))+112#64) ++
      staleTrace initial.pc
  | .leave => finishTrace initial

inductive Step (c : Driver l i d code initial) : OnPong.Op → State → Event → State → Prop where
  | body {s t part xs}
      (path : Replay initial.pc (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l i d part).length) :
      Step c (.body part) s (.body xs) t
  | seqField {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (msg_fieldEvents initial.pc).length)
      (child : Discv5.Requirements.MsgField.ARM64.Completed u t ys) :
      Step c .seqField s (.seqField xs ys) t
  | seqItem {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (item_uintEvents initial.pc).length)
      (child : ItemUInt.ARM64.Completed u t ys) :
      Step c .seqItem s (.seqItem xs ys) t
  | loadId {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (load_beEvents initial.pc).length)
      (child : LoadBE.ARM64.Completed u t ys) :
      Step c .loadId s (.loadId xs ys) t
  | identify {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (request_matchEvents initial.pc).length)
      (child : RequestMatch.ARM64.Completed u t ys) :
      Step c .identify s (.identify xs ys) t
  | ipField {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (msg_field_4Events initial.pc).length)
      (child : Discv5.Requirements.MsgField.ARM64.Completed u t ys) :
      Step c .ipField s (.ipField xs ys) t
  | portField {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (msg_field_5Events initial.pc).length)
      (child : Discv5.Requirements.MsgField.ARM64.Completed u t ys) :
      Step c .portField s (.portField xs ys) t
  | portItem {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (item_uint_6Events initial.pc).length)
      (child : ItemUInt.ARM64.Completed u t ys) :
      Step c .portItem s (.portItem xs ys) t
  | reserve {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (actionEvents initial.pc).length)
      (child : Action.ARM64.Completed u t ys) :
      Step c .reserve s (.reserve xs ys) t
  | copyIP {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (copyEvents initial.pc).length)
      (child : Copy.ARM64.Completed u t ys) :
      Step c .copyIP s (.copyIP xs ys) t
  | copyId {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (copy_9Events initial.pc).length)
      (child : Copy.ARM64.Completed u t ys) :
      Step c .copyId s (.copyId xs ys) t
  | retire {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (request_endEvents initial.pc).length)
      (child : RequestEnd.ARM64.Execution (c.retire u) ys t) :
      Step c .retire s (.retire xs ys) t
  | find {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (node_findEvents initial.pc).length)
      (child : NodeFind.ARM64.Completed u t ys) :
      Step c .find s (.find xs ys) t
  | request {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (request_startEvents initial.pc).length)
      (child : RequestStart.ARM64.Execution (c.request u) ys t) :
      Step c .request s (.request xs ys) t

def Execution (c : Driver l i d code initial) := Chain (Step c) (route i d) initial
def Reached (c : Driver l i d code initial) := RequestDispatch.Prefix (Step c) (route i d) initial

end Discv5.OnPong.ARM64
