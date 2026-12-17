import ImportedProofs.Discv5OnFindNode.Indexing
import ImportedProofs.Discv5OnFindNode.ARM64ParseFrame
import ImportedProofs.Discv5OnFindNode.ARM64UniqueFrame
import ImportedProofs.Discv5OnFindNode.ARM64SelectFrame
import ImportedProofs.Discv5OnFindNode.ARM64ScanFrame
import ImportedProofs.Discv5OnFindNode.ARM64Opening
import ImportedProofs.Discv5OnFindNode.ARM64Edit
import ImportedProofs.Discv5OnFindNode.ARM64Packing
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

structure Parsing (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : State)
    (atPC : Address) (j : Nat) (ds : List Nat) (s : State) : Prop
    extends Pinned l code initial atPC s where
  kept : Preserved l initial.mem s.mem
  valid : Valid ds
  cells : Distances l s.mem ds
  ix : s.readReg64 (.gpr 20) = num j
  limitReg : s.readReg64 (.gpr 21) = num (limit i.query)
  baseReg : s.readReg64 (.gpr 27) = origin l i.query
  nDist : s.readReg64 (.gpr 22) = num ds.length

structure Probing (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : State)
    (atPC : Address) (j : Nat) (ds : List Nat) (v : Word) (n : Nat) (s : State) : Prop
    extends Parsing l i d code initial atPC j ds s where
  value : s.readReg64 (.gpr 24) = v
  idx : s.readReg64 (.gpr 11) = num n
  arr : s.readReg64 (.gpr 10) = l.scratch.base + 13280#64
  room : ds.length < 16

structure Choosing (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : State)
    (atPC : Address) (ds : List Nat) (n : Nat) (ys : List Selector) (s : State) : Prop
    extends Pinned l code initial atPC s where
  kept : Preserved l initial.mem s.mem
  valid : Valid ds
  cells : Distances l s.mem ds
  picks : Choices l s.mem ys
  bound : ys.length ≤ 16
  nDist : s.readReg64 (.gpr 22) = num ds.length
  outCount : s.readReg64 (.gpr 23) = num ys.length
  baseReg : s.readReg64 (.gpr 27) = num n

def Wanted (_l : Layout) (s : State) (dist : Nat) :=
  s.readReg64 (.gpr 24) = num dist

structure Scanning (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : State)
    (atPC : Address) (ds : List Nat) (n : Nat) (ys : List Selector) (dist j : Nat) (s : State) : Prop
    extends Choosing l i d code initial atPC ds n ys s where
  value : Wanted l s dist
  small : dist ≤ 256
  fit : j < 442
  peer : s.readReg64 (.gpr 25) = memberAt l j
  remaining : s.readReg64 (.gpr 26) = num (442-j)

def Inv (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : State) : Phase → State → Prop
  | .entry, s => s = initial
  | .field, s => s = (pushed initial 6)
  | .present, s =>
    Pinned l code initial (sitePC initial.pc 10) s ∧
    Preserved l initial.mem s.mem ∧
    s.readReg64 (.gpr 0) = field l i.query
  | .kind, s =>
    Pinned l code initial (sitePC initial.pc 11) s ∧
    Preserved l initial.mem s.mem ∧
    s.readReg64 (.gpr 0) = field l i.query ∧
    field l i.query ≠ 0#64
  | .parse, s =>
    Pinned l code initial (sitePC initial.pc 15) s ∧
    Preserved l initial.mem s.mem ∧
    s.readReg64 (.gpr 19) = field l i.query
  | .inspect j ds, s =>
    Parsing l i d code initial (sitePC initial.pc 25) j ds s
  | .item j ds z, s =>
    Parsing l i d code initial (sitePC initial.pc 27) j ds s ∧
    OnFindNode.Child i.query j z
  | .decode j ds z, s =>
    Parsing l i d code initial (sitePC initial.pc 32) j ds s ∧
    s.readReg64 (.gpr 1) = (if (scalar z).isSome then 1#64 else 0#64) ∧
    (∀ v, scalar z = some v → s.readReg64 (.gpr 0) = v)
  | .range j ds v, s =>
    Parsing l i d code initial (sitePC initial.pc 33) j ds s ∧
    s.readReg64 (.gpr 0) = v
  | .capacity j ds v, s =>
    Parsing l i d code initial (sitePC initial.pc 36) j ds s ∧
    s.readReg64 (.gpr 24) = v
  | .probe j ds v n, s =>
    Probing l i d code initial (sitePC initial.pc 41) j ds v n s
  | .compare j ds v n, s =>
    Probing l i d code initial (sitePC initial.pc 43) j ds v n s ∧
    n < ds.length
  | .advance j ds v n, s =>
    Probing l i d code initial (sitePC initial.pc 46) j ds v n s
  | .insert j ds v, s =>
    Probing l i d code initial (sitePC initial.pc 48) j ds v ds.length s
  | .beginSelect ds, s =>
    Parsing l i d code initial (sitePC initial.pc 51) (limit i.query) ds s
  | .results ds n ys, s =>
    Choosing l i d code initial (sitePC initial.pc 53) ds n ys s
  | .room ds n ys, s =>
    Choosing l i d code initial (sitePC initial.pc 55) ds n ys s
  | .next ds n ys, s =>
    Choosing l i d code initial (sitePC initial.pc 57) ds n ys s ∧
    ys.length < 16
  | .self ds n ys, s =>
    Choosing l i d code initial (sitePC initial.pc 62) ds n ys s ∧
    ys.length < 16
  | .remote ds n ys dist, s =>
    Choosing l i d code initial (sitePC initial.pc 67) ds n ys s ∧
    Wanted l s dist ∧
    dist ≤ 256 ∧
    ys.length < 16
  | .scan ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.pc 70) ds n ys dist j s
  | .marker ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.pc 72) ds n ys dist j s ∧
    ys.length < 16
  | .live ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.pc 75) ds n ys dist j s ∧
    ys.length < 16 ∧
    (i.table.slots j).marker = 1
  | .distance ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.pc 77) ds n ys dist j s ∧
    ys.length < 16 ∧
    active i j
  | .matchId ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.pc 81) ds n ys dist j s ∧
    ys.length < 16 ∧
    s.readReg64 (.gpr 0) = num (distance i j)
  | .put ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.pc 83) ds n ys dist j s ∧
    ys.length < 16
  | .step ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.pc 87) ds n ys dist j s
  | .done ds n ys, s =>
    Choosing l i d code initial (sitePC initial.pc 90) ds n ys s
  | .measure, s =>
    Pinned l code initial (sitePC initial.pc 91) s ∧
    s.readReg64 (.gpr 23) = (measure l i).hi ∧
    NodesPack.InputAt l (measure l i) d s.mem ∧
    Preserved l initial.mem s.mem ∧
    (∃ ys, selected i = some ys ∧ Choices l s.mem ys)
  | .send, s =>
    Pinned l code initial (sitePC initial.pc 96) s ∧
    s.readReg64 (.gpr 23) = (response l i).hi ∧
    s.readReg64 (.gpr 0) = (response l i).total ∧
    NodesPack.InputAt l (response l i) d s.mem ∧
    Preserved l initial.mem s.mem ∧
    (∃ ys, selected i = some ys ∧ Choices l s.mem ys)
  | .leave, s =>
    Pinned l code initial (sitePC initial.pc 101) s ∧
    Outcome l i d initial.mem s.mem
  | .returned, s => Returned initial s ∧ Outcome l i d initial.mem s.mem

end Discv5.OnFindNode.ARM64
