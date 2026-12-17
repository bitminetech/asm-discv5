import ImportedProofs.Discv5OnNodes.ARM64EndEntry

noncomputable section
namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : NodesRecord.ARM64.Binding} {x : Item}

structure Driver (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : State) where
  image : NodesRecord.ARM64.Binding
  retire : ∀ s u : State, RequestEnd.ARM64.Driver l (closing l i d (reader s) s.mem) (directory l (closing l i d (reader s) s.mem) d s.mem) (queued l d s.mem) (borrow l code) u

inductive Event where
  | body (xs : List Access)
  | totalField (xs : List Access) (ys : List Discv5.Model.MsgField.ARM64.Observation)
  | totalItem (xs : List Access) (ys : List ItemUInt.ARM64.Access)
  | loadId (xs : List Access) (ys : List LoadBE.ARM64.Access)
  | identify (xs : List Access) (ys : List RequestMatch.ARM64.Access)
  | recordsField (xs : List Access) (ys : List Discv5.Model.MsgField.ARM64.Observation)
  | visit (xs : List Access) (area : NodesRecord.Layout) (ys : NodesRecord.ARM64.History area) (wrapperSteps : Nat)
  | retire (xs : List Access) (ys : List RequestEnd.ARM64.Event)

def localTrace (initial : State) (l : Layout) (i : Input) : Local → List Access
  | .enter => startTrace initial ++
      setupEvents initial.pc
  | .idSize => readSizeTrace initial.pc (l.scratch.base+72#64) ++
      idSizeTrace initial.pc
  | .totalTest => item_uintResultTrace initial.pc
  | .saveCount => takeTotalTrace initial.pc
  | .present => msg_field_2ResultTrace initial.pc
  | .kind => readKindTrace initial.pc (field l i.query 2) ++
      kindTrace initial.pc
  | .saveRoot => []
  | .matchTest => request_matchResultTrace initial.pc
  | .select => selectRequestTrace initial.pc ++
      purposeTrace initial.pc ((requestPtr l i)+126#64) ++
      forLookupTrace initial.pc
  | .activate => whichTrace initial.pc ((requestPtr l i)+127#64) ++
      [mark initial.pc 41,mark initial.pc 42] ++
      tableTrace initial.pc l.scratch.base ++
      [mark initial.pc 49] ++
      activeLookupTrace initial.pc ((LookupAdvance.lookupArea l (rowIndex i)).base+32#64) ++
      [mark initial.pc 51,mark initial.pc 52]
  | .prepare => makeHeaderTrace initial.pc ++
      readOffsetTrace initial.pc ((OnPong.header l)+8#64) ++
      originTrace initial.pc ++
      [mark initial.pc 58] ++
      readSpanTrace initial.pc ((field l i.query 2)+24#64) ++
      getLimitTrace initial.pc
  | .inspect => itemsTrace initial.pc
  | .advance j => [mark initial.pc 64] ++
      childSpanTrace initial.pc ((OnPong.location l i.query j)+24#64)
  | .again => repeatChildTrace initial.pc
  | .known => oldTotalTrace initial.pc ((requestPtr l i)+138#64) ++
      knownTotalTrace initial.pc
  | .setLimit => fiveTrace initial.pc ++
      [mark initial.pc 92,mark initial.pc 93] ++
      oneTrace initial.pc ++
      [mark initial.pc 95,mark initial.pc 96] ++
      setTotalTrace initial.pc ((requestPtr l i)+138#64)
  | .increase => seenTrace initial.pc ((requestPtr l i)+137#64) ++
      [mark initial.pc 99] ++
      setSeenTrace initial.pc ((requestPtr l i)+137#64) ++
      [mark initial.pc 101,mark initial.pc 102]
  | .afterEnd => afterEndTrace initial.pc
  | .extend => readNowTrace initial.pc (l.scratch.base+24#64) ++
      addSecondTrace initial.pc ++
      extendDeadlineTrace initial.pc ((requestPtr l i)+128#64)
  | .leave => finishTrace initial

inductive Step (c : Driver l i d code initial) : OnNodes.Op → State → Event → State → Prop where
  | body {s t part xs}
      (path : Replay initial.pc (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l i part).length) :
      Step c (.body part) s (.body xs) t
  | totalField {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (msg_fieldEvents initial.pc).length)
      (child : Discv5.Requirements.MsgField.ARM64.Completed u t ys) :
      Step c .totalField s (.totalField xs ys) t
  | totalItem {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (item_uintEvents initial.pc).length)
      (child : ItemUInt.ARM64.Completed u t ys) :
      Step c .totalItem s (.totalItem xs ys) t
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
  | recordsField {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (msg_field_2Events initial.pc).length)
      (child : Discv5.Requirements.MsgField.ARM64.Completed u t ys) :
      Step c .recordsField s (.recordsField xs ys) t
  | visit {s u t xs j x ys}
      (e : NodesRecord.ARM64.Entry (visitLayout l i j x) u c.image)
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (nodes_recordEvents initial.pc).length)
      (child : NodesRecord.ARM64.Run e ys t) :
      Step c (.visit j x) s (.visit xs (visitLayout l i j x) ys (ys.wrapper u e.request).length) t
  | retire {s u t xs ys}
      (path : Replay initial.pc (continuation initial) s xs u)
      (len : xs.length = (request_endEvents initial.pc).length)
      (child : RequestEnd.ARM64.Execution (c.retire s u) ys t) :
      Step c .retire s (.retire xs ys) t

def Execution (c : Driver l i d code initial) := Chain (Step c) (route i) initial
def Reached (c : Driver l i d code initial) := RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.OnNodes.ARM64
