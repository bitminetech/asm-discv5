import ImportedProofs.Discv5OnPong.Facts
import ImportedProofs.Discv5OnPong.X86_64RefreshEntry
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

structure Driver (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Cpu) where
  retire : ∀ u, RequestEnd.X86_64.Driver l (ending l i (after i d) (indexOf i)) (fun _ => after i d) (after i d) (borrow l code) u
  request : ∀ u, RequestStart.X86_64.Driver (sendLayout l) (after i d) (ask l (peerOf i)) (borrow l code) u

inductive Event where
  | body (xs : List Access)
  | seqField (xs : List Access) (ys : List Discv5.Model.MsgField.X86_64.Observation)
  | seqItem (xs : List Access) (ys : List ItemUInt.X86_64.Access)
  | loadId (xs : List Access) (ys : List LoadBE.X86_64.Access)
  | identify (xs : List Access) (ys : List RequestMatch.X86_64.Access)
  | ipField (xs : List Access) (ys : List Discv5.Model.MsgField.X86_64.Observation)
  | portField (xs : List Access) (ys : List Discv5.Model.MsgField.X86_64.Observation)
  | portItem (xs : List Access) (ys : List ItemUInt.X86_64.Access)
  | reserve (xs : List Access) (ys : Action.X86_64.Transcript)
  | copyIP (xs : List Access) (ys : List Copy.X86_64.Observation)
  | copyId (xs : List Access) (ys : List Copy.X86_64.Observation)
  | retire (xs : List Access) (ys : List RequestEnd.X86_64.Event)
  | find (xs : List Access) (ys : List NodeFind.X86_64.Access)
  | request (xs : List Access) (ys : List RequestStart.X86_64.Event)

def localTrace (initial : Cpu) (l : Layout) (i : Input) (d : SendMessage.Input) :
    Local → List Access
  | .enter => startTrace initial ++
      setupEvents initial.rip
  | .idSize => idSizeTrace initial.rip l.scratch.base
  | .seqTest => item_uintResultTrace initial.rip
  | .saveSeq => takeSeqTrace initial.rip
  | .matchTest => request_matchResultTrace initial.rip
  | .saveRequest => takeRequestTrace initial.rip
  | .ipTest => msg_field_4ResultTrace initial.rip
  | .ipKind => readKindTrace initial.rip ++
      kindTrace initial.rip (ipRoot l i.query)
  | .four => readSizeIPTrace initial.rip ((ipRoot l i.query)+16#64) ++
      ipv4Trace initial.rip
  | .sixteen => ipv6Trace initial.rip
  | .portTest => item_uint_6ResultTrace initial.rip
  | .portBound => badPortTrace initial.rip
  | .room => actionResultTrace initial.rip
  | .writePort => takeActionTrace initial.rip (top l) ++
      portWriteTrace initial.rip (baseAt l d 16)
  | .version => versionsTrace initial.rip ++
      familyTrace initial.rip ++
      versionWriteTrace initial.rip (baseAt l d 24)
  | .payload => ipStartTrace initial.rip ((ipRoot l i.query)+8#64) ++
      [event initial.rip 69]
  | .findTest => node_findResultTrace initial.rip
  | .compare => selectPeerTrace initial.rip ++
      staleTrace initial.rip ((member l (peerOf i))+112#64)
  | .leave => finishTrace initial

inductive Step (c : Driver l i d code initial) : OnPong.Op → Cpu → Event → Cpu → Prop where
  | body {s t part xs}
      (path : Replay initial.rip (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l i d part).length) :
      Step c (.body part) s (.body xs) t
  | seqField {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (msg_fieldEvents initial.rip (top l)).length)
      (child : Discv5.Requirements.MsgField.X86_64.Completed u t ys) :
      Step c .seqField s (.seqField xs ys) t
  | seqItem {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (item_uintEvents initial.rip (top l)).length)
      (child : ItemUInt.X86_64.Completed u t ys) :
      Step c .seqItem s (.seqItem xs ys) t
  | loadId {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (load_beEvents initial.rip (top l)).length)
      (child : LoadBE.X86_64.Completed u t ys) :
      Step c .loadId s (.loadId xs ys) t
  | identify {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (request_matchEvents initial.rip (top l)).length)
      (child : RequestMatch.X86_64.Completed u t ys) :
      Step c .identify s (.identify xs ys) t
  | ipField {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (msg_field_4Events initial.rip (top l)).length)
      (child : Discv5.Requirements.MsgField.X86_64.Completed u t ys) :
      Step c .ipField s (.ipField xs ys) t
  | portField {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (msg_field_5Events initial.rip (top l)).length)
      (child : Discv5.Requirements.MsgField.X86_64.Completed u t ys) :
      Step c .portField s (.portField xs ys) t
  | portItem {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (item_uint_6Events initial.rip (top l)).length)
      (child : ItemUInt.X86_64.Completed u t ys) :
      Step c .portItem s (.portItem xs ys) t
  | reserve {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (takePortTrace initial.rip (top l) ++ actionEvents initial.rip (top l)).length)
      (child : Action.X86_64.Completed u t ys) :
      Step c .reserve s (.reserve xs ys) t
  | copyIP {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (copyEvents initial.rip (top l)).length)
      (child : Copy.X86_64.Completed u t ys) :
      Step c .copyIP s (.copyIP xs ys) t
  | copyId {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (copy_9Events initial.rip (top l)).length)
      (child : Copy.X86_64.Completed u t ys) :
      Step c .copyId s (.copyId xs ys) t
  | retire {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (request_endEvents initial.rip (top l)).length)
      (child : RequestEnd.X86_64.Execution (c.retire u) ys t) :
      Step c .retire s (.retire xs ys) t
  | find {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (node_findEvents initial.rip (top l)).length)
      (child : NodeFind.X86_64.Completed u t ys) :
      Step c .find s (.find xs ys) t
  | request {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (request_startEvents initial.rip (top l)).length)
      (child : RequestStart.X86_64.Execution (c.request u) ys t) :
      Step c .request s (.request xs ys) t

def Execution (c : Driver l i d code initial) := Chain (Step c) (route i d) initial
def Reached (c : Driver l i d code initial) := RequestDispatch.Prefix (Step c) (route i d) initial

end Discv5.OnPong.X86_64
