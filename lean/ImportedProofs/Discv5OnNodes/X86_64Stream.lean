import ImportedProofs.Discv5OnNodes.X86_64EndEntry

noncomputable section
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
variable {image : ENRDecode.X86_64.LinkLayout} {x : Item}

structure Driver (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Cpu) where
  image : ENRDecode.X86_64.LinkLayout
  retire : ∀ s u : Cpu, RequestEnd.X86_64.Driver l (closing l i d (reader s) (byteView s.mem)) (directory l (closing l i d (reader s) (byteView s.mem)) d (byteView s.mem)) (queued l d (byteView s.mem)) (borrow l code) u

inductive Event where
  | body (xs : List Access)
  | totalField (xs : List Access) (ys : List Discv5.Model.MsgField.X86_64.Observation)
  | totalItem (xs : List Access) (ys : List ItemUInt.X86_64.Access)
  | loadId (xs : List Access) (ys : List LoadBE.X86_64.Access)
  | identify (xs : List Access) (ys : List RequestMatch.X86_64.Access)
  | recordsField (xs : List Access) (ys : List Discv5.Model.MsgField.X86_64.Observation)
  | visit (xs : List Access) (area : NodesRecord.Layout) (ys : NodesRecord.X86_64.History area) (wrapperSteps : Nat)
  | retire (xs : List Access) (ys : List RequestEnd.X86_64.Event)

def localTrace (initial : Cpu) (l : Layout) (i : Input) : Local → List Access
  | .enter => startTrace initial ++
      setupEvents initial.rip
  | .idSize => idSizeTrace initial.rip l.scratch.base
  | .totalTest => item_uintResultTrace initial.rip
  | .saveCount => takeTotalTrace initial.rip (top l)
  | .present => msg_field_2ResultTrace initial.rip
  | .kind => kindTrace initial.rip (field l i.query 2)
  | .saveRoot => saveListTrace initial.rip (top l+8#64)
  | .matchTest => request_matchResultTrace initial.rip
  | .select => selectRequestTrace initial.rip ++
      forLookupTrace initial.rip (requestPtr l i)
  | .activate => whichTrace initial.rip ((requestPtr l i)+127#64) ++
      [event initial.rip 41] ++
      tableTrace initial.rip l.scratch.base ++
      [readEvent initial.rip 44 ((LookupAdvance.lookupArea l (rowIndex i)).base+32) 8,event initial.rip 45]
  | .prepare => makeHeaderTrace initial.rip ++
      readOffsetTrace initial.rip ((OnPong.header l)+8#64) ++
      listPointerTrace initial.rip (top l+8#64) ++
      originTrace initial.rip ++
      readSpanTrace initial.rip ((field l i.query 2)+24#64) ++
      getLimitTrace initial.rip
  | .inspect => itemsTrace initial.rip
  | .advance j => getChildTrace initial.rip ++
      childSpanTrace initial.rip ((OnPong.location l i.query j)+24#64)
  | .again => repeatChildTrace initial.rip
  | .known => oldTotalTrace initial.rip ((requestPtr l i)+138#64) ++
      [event initial.rip 67,event initial.rip 68]
  | .setLimit => takeTotalBackTrace initial.rip (top l) ++
      fiveTrace initial.rip ++
      [event initial.rip 71,event initial.rip 72] ++
      oneTrace initial.rip ++
      [event initial.rip 74,event initial.rip 75] ++
      setTotalTrace initial.rip ((requestPtr l i)+138#64)
  | .increase => seenTrace initial.rip ((requestPtr l i)+137#64) ++
      [event initial.rip 78] ++
      setSeenTrace initial.rip ((requestPtr l i)+137#64) ++
      [event initial.rip 80,event initial.rip 81]
  | .afterEnd => afterEndTrace initial.rip
  | .extend => readNowTrace initial.rip (l.scratch.base+24#64) ++
      addSecondTrace initial.rip ++
      extendDeadlineTrace initial.rip ((requestPtr l i)+128#64)
  | .leave => finishTrace initial

inductive Step (c : Driver l i d code initial) : OnNodes.Op → Cpu → Event → Cpu → Prop where
  | body {s t part xs}
      (path : Replay initial.rip (continuation initial) s xs t)
      (len : xs.length = (localTrace initial l i part).length) :
      Step c (.body part) s (.body xs) t
  | totalField {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (msg_fieldEvents initial.rip (top l)).length)
      (child : Discv5.Requirements.MsgField.X86_64.Completed u t ys) :
      Step c .totalField s (.totalField xs ys) t
  | totalItem {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (item_uintEvents initial.rip (top l)).length)
      (child : ItemUInt.X86_64.Completed u t ys) :
      Step c .totalItem s (.totalItem xs ys) t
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
  | recordsField {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (msg_field_2Events initial.rip (top l)).length)
      (child : Discv5.Requirements.MsgField.X86_64.Completed u t ys) :
      Step c .recordsField s (.recordsField xs ys) t
  | visit {s u t xs j x ys}
      (e : NodesRecord.X86_64.Entry (visitLayout l i j x) u c.image)
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (nodes_recordEvents initial.rip (top l)).length)
      (child : NodesRecord.X86_64.Run e ys t) :
      Step c (.visit j x) s (.visit xs (visitLayout l i j x) ys (ys.wrapper u e.request).length) t
  | retire {s u t xs ys}
      (path : Replay initial.rip (continuation initial) s xs u)
      (len : xs.length = (request_endEvents initial.rip (top l)).length)
      (child : RequestEnd.X86_64.Execution (c.retire s u) ys t) :
      Step c .retire s (.retire xs ys) t

def Execution (c : Driver l i d code initial) := Chain (Step c) (route i) initial
def Reached (c : Driver l i d code initial) := RequestDispatch.Prefix (Step c) (route i) initial

end Discv5.OnNodes.X86_64
