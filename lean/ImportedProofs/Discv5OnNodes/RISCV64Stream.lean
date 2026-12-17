import ImportedProofs.Discv5OnNodes.RISCV64EndEntry

noncomputable section
namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.RISCV64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.RISCV64.LinkedImage} {x : Item}

structure Driver (p : Placement) (base : Address) (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Machine) where
  image : ENRDecode.RISCV64.LinkedImage
  retire : ∀ s u : Machine, RequestEnd.RISCV64.Driver p (childPC base .request_end) l (closing l i d (reader p s) (ramView p s)) (directory l (closing l i d (reader p s) (ramView p s)) d (ramView p s)) (queued l d (ramView p s)) (borrow l code) u

inductive Event where
  | body (xs : List Access)
  | totalField (xs : List Access) (ys : List Discv5.Model.MsgField.RISCV64.Observation)
  | totalItem (xs : List Access) (ys : List ItemUInt.RISCV64.Access)
  | loadId (xs : List Access) (ys : List LoadBE.RISCV64.Access)
  | identify (xs : List Access) (ys : List RequestMatch.RISCV64.Access)
  | recordsField (xs : List Access) (ys : List Discv5.Model.MsgField.RISCV64.Observation)
  | visit (xs : List Access) (area : NodesRecord.Layout) (ys : NodesRecord.RISCV64.History area) (wrapperSteps : Nat)
  | retire (xs : List Access) (ys : List RequestEnd.RISCV64.Event)

def localTrace (base : Address) (initial : Machine) (l : Layout) (i : Input) : Local → List Access
  | .enter => startTrace base initial ++
      setupEvents base
  | .idSize => readSizeTrace base l.scratch.base ++
      idSizeTrace base
  | .totalTest => item_uintResultTrace base
  | .saveCount => takeTotalTrace base
  | .present => msg_field_2ResultTrace base
  | .kind => readKindTrace base (field l i.query 2) ++
      kindTrace base
  | .saveRoot => []
  | .matchTest => request_matchResultTrace base
  | .select => selectRequestTrace base ++
      purposeTrace base (requestPtr l i) ++
      forLookupTrace base
  | .activate => whichTrace base (requestPtr l i) ++
      [mark base 48,mark base 49] ++
      getStateTrace base l.scratch.base ++
      lookupBaseTrace base ++
      activeLookupTrace base (LookupAdvance.lookupArea l (rowIndex i)).base ++
      inactiveTrace base ++
      (if i.active (chosen i).index.toNat = 0 then [] else keepLookupTrace base)
  | .prepare => makeHeaderTrace base ++
      readOffsetTrace base (OnPong.header l) ++
      originTrace base ++
      readSpanTrace base (field l i.query 2) ++
      getLimitTrace base
  | .inspect => itemsTrace base
  | .advance j => getChildTrace base ++
      childSpanTrace base (OnPong.location l i.query j)
  | .again => repeatChildTrace base
  | .known => oldTotalTrace base (requestPtr l i) ++
      knownTotalTrace base
  | .setLimit => fiveTrace base ++
      atCapTrace base ++
      (if (reported i).toNat < 5 then chooseTotalTrace base else []) ++
      positiveTrace base ++
      (if capped (reported i) = 0 then oneTrace base else []) ++
      setTotalTrace base (requestPtr l i)
  | .increase => seenTrace base (requestPtr l i) ++
      countTrace base ++
      setSeenTrace base (requestPtr l i) ++
      needMoreTrace base
  | .afterEnd => afterEndTrace base
  | .extend => readNowTrace base l.scratch.base ++
      addSecondTrace base ++
      extendDeadlineTrace base (requestPtr l i)
  | .leave => exitTrace initial base

inductive Step (c : Driver p base l i d code initial) : OnNodes.Op → Machine → Event → Machine → Prop where
  | body {s t part xs}
      (path : BodyReplay base (link initial) s xs t)
      (len : xs.length = (localTrace base initial l i part).length) :
      Step c (.body part) s (.body xs) t
  | totalField {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (msg_fieldEvents base).length)
      (child : Discv5.Requirements.MsgField.RISCV64.Completed u t ys) :
      Step c .totalField s (.totalField xs ys) t
  | totalItem {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (item_uintEvents base).length)
      (child : ItemUInt.RISCV64.Completed (copyPlacement p) (childPC base .item_uint) u t ys) :
      Step c .totalItem s (.totalItem xs ys) t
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
  | recordsField {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (msg_field_2Events base).length)
      (child : Discv5.Requirements.MsgField.RISCV64.Completed u t ys) :
      Step c .recordsField s (.recordsField xs ys) t
  | visit {s u t xs j x ys}
      (e : NodesRecord.RISCV64.Entry (visitLayout l i j x) p (childPC base .nodes_record) u c.image)
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (nodes_recordEvents base).length)
      (child : NodesRecord.RISCV64.Run e ys t) :
      Step c (.visit j x) s (.visit xs (visitLayout l i j x) ys (ys.wrapper u (childPC base .nodes_record) e.request).length) t
  | retire {s u t xs ys}
      (path : BodyReplay base (link initial) s xs u)
      (len : xs.length = (request_endEvents base).length)
      (child : RequestEnd.RISCV64.Execution (c.retire s u) ys t) :
      Step c .retire s (.retire xs ys) t

def Execution (c : Driver p base l i d code initial) := Chain (Step c) (route i) initial
def Reached (c : Driver p base l i d code initial) := RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.OnNodes.RISCV64
