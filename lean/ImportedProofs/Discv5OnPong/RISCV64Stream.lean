import ImportedProofs.Discv5OnPong.Facts
import ImportedProofs.Discv5OnPong.RISCV64RefreshEntry
noncomputable section

namespace Discv5.OnPong.RISCV64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

structure Driver (p : Placement) (base : Address) (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Machine) where
  retire : ∀ u, RequestEnd.RISCV64.Driver p (childPC base .request_end) l (ending l i (after i d) (indexOf i)) (fun _ => after i d) (after i d) (borrow l code) u
  request : ∀ u, RequestStart.RISCV64.Driver p (childPC base .request_start) (sendLayout l) (after i d) (ask l (peerOf i)) (borrow l code) u

inductive Event where
  | body (xs : List Access)
  | seqField (xs : List Access) (ys : List Discv5.Model.MsgField.RISCV64.Observation)
  | seqItem (xs : List Access) (ys : List ItemUInt.RISCV64.Access)
  | loadId (xs : List Access) (ys : List LoadBE.RISCV64.Access)
  | identify (xs : List Access) (ys : List RequestMatch.RISCV64.Access)
  | ipField (xs : List Access) (ys : List Discv5.Model.MsgField.RISCV64.Observation)
  | portField (xs : List Access) (ys : List Discv5.Model.MsgField.RISCV64.Observation)
  | portItem (xs : List Access) (ys : List ItemUInt.RISCV64.Access)
  | reserve (xs : List Access) (ys : Action.RISCV64.Transcript)
  | copyIP (xs : List Access) (ys : List Copy.RISCV64.Access)
  | copyId (xs : List Access) (ys : List Copy.RISCV64.Access)
  | retire (xs : List Access) (ys : List RequestEnd.RISCV64.Event)
  | find (xs : List Access) (ys : List NodeFind.RISCV64.Access)
  | request (xs : List Access) (ys : List RequestStart.RISCV64.Event)

def localTrace (base : Address) (initial : Machine) (l : Layout) (i : Input) (d : SendMessage.Input) :
    Local → List Access
  | .enter => startTrace base initial ++
      setupEvents base
  | .idSize => readSizeTrace base l.scratch.base ++
      idSizeTrace base
  | .seqTest => item_uintResultTrace base
  | .saveSeq => takeSeqTrace base
  | .matchTest => request_matchResultTrace base
  | .saveRequest => takeRequestTrace base
  | .ipTest => msg_field_4ResultTrace base
  | .ipKind => readKindTrace base (ipRoot l i.query) ++
      kindTrace base
  | .four => readSizeIPTrace base (ipRoot l i.query) ++
      ipv4Trace base
  | .sixteen => ipv6Trace base
  | .portTest => item_uint_6ResultTrace base
  | .portBound => takePortTrace base ++
      badPortTrace base
  | .room => actionResultTrace base
  | .writePort => takeActionTrace base ++
      portWriteTrace base (slot l d).base
  | .version => versionsTrace base ++
      familyTrace base ++
      (if octets i = 4 then [] else sixTrace base) ++
      versionWriteTrace base (slot l d).base
  | .payload => ipStartTrace base ++
      readOffsetTrace base (ipRoot l i.query) ++
      ipOriginTrace base
  | .findTest => node_findResultTrace base
  | .compare => selectPeerTrace base (member l (peerOf i)) ++
      staleTrace base
  | .leave => exitTrace initial base

inductive Step (c : Driver p base l i d code initial) : OnPong.Op → Machine → Event → Machine → Prop where
  | body {s t part xs}
      (path : BodyReplay base (link initial) s xs t)
      (len : xs.length = (localTrace base initial l i d part).length) :
      Step c (.body part) s (.body xs) t
  | seqField {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (msg_fieldEvents base).length)
      (child : Discv5.Requirements.MsgField.RISCV64.Completed u t ys) :
      Step c .seqField s (.seqField xs ys) t
  | seqItem {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (item_uintEvents base).length)
      (child : ItemUInt.RISCV64.Completed (copyPlacement p) (childPC base .item_uint) u t ys) :
      Step c .seqItem s (.seqItem xs ys) t
  | loadId {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (load_beEvents base).length)
      (child : LoadBE.RISCV64.Completed (childPC base .load_be) u t ys) :
      Step c .loadId s (.loadId xs ys) t
  | identify {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (request_matchEvents base).length)
      (child : RequestMatch.RISCV64.Completed (childPC base .request_match) u t ys) :
      Step c .identify s (.identify xs ys) t
  | ipField {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (msg_field_4Events base).length)
      (child : Discv5.Requirements.MsgField.RISCV64.Completed u t ys) :
      Step c .ipField s (.ipField xs ys) t
  | portField {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (msg_field_5Events base).length)
      (child : Discv5.Requirements.MsgField.RISCV64.Completed u t ys) :
      Step c .portField s (.portField xs ys) t
  | portItem {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (item_uint_6Events base).length)
      (child : ItemUInt.RISCV64.Completed (copyPlacement p) (childPC base .item_uint) u t ys) :
      Step c .portItem s (.portItem xs ys) t
  | reserve {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (actionEvents base).length)
      (child : Action.RISCV64.Completed (childPC base .action) u t ys) :
      Step c .reserve s (.reserve xs ys) t
  | copyIP {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (copyEvents base).length)
      (child : Copy.RISCV64.Call (childPC base .copy) u t ys) :
      Step c .copyIP s (.copyIP xs ys) t
  | copyId {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (copy_9Events base).length)
      (child : Copy.RISCV64.Call (childPC base .copy) u t ys) :
      Step c .copyId s (.copyId xs ys) t
  | retire {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (request_endEvents base).length)
      (child : RequestEnd.RISCV64.Execution (c.retire u) ys t) :
      Step c .retire s (.retire xs ys) t
  | find {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (node_findEvents base).length)
      (child : NodeFind.RISCV64.Completed (childPC base .node_find) u t ys) :
      Step c .find s (.find xs ys) t
  | request {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (request_startEvents base).length)
      (child : RequestStart.RISCV64.Execution (c.request u) ys t) :
      Step c .request s (.request xs ys) t

def Execution (c : Driver p base l i d code initial) := Chain (Step c) (route i d) initial
def Reached (c : Driver p base l i d code initial) := RequestDispatch.Prefix (Step c) (route i d) initial

end Discv5.OnPong.RISCV64
