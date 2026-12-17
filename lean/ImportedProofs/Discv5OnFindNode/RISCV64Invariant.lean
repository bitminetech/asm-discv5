import ImportedProofs.Discv5OnFindNode.Indexing
import ImportedProofs.Discv5OnFindNode.RISCV64ParseFrame
import ImportedProofs.Discv5OnFindNode.RISCV64UniqueFrame
import ImportedProofs.Discv5OnFindNode.RISCV64SelectFrame
import ImportedProofs.Discv5OnFindNode.RISCV64ScanFrame
import ImportedProofs.Discv5OnFindNode.RISCV64Opening
import ImportedProofs.Discv5OnFindNode.RISCV64Edit
import ImportedProofs.Discv5OnFindNode.RISCV64Packing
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

structure Parsing (p : Placement) (base : Address) (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Machine)
    (atPC : Address) (j : Nat) (ds : List Nat) (s : Machine) : Prop
    extends Pinned p base l code initial atPC s where
  kept : Preserved l (ramView p initial) (ramView p s)
  valid : Valid ds
  cells : Distances l (ramView p s) ds
  ix : s.regs.get? .x18 = some (num j)
  limitReg : s.regs.get? .x19 = some (num (limit i.query))
  baseReg : s.regs.get? .x25 = some (origin l i.query)
  nDist : s.regs.get? .x20 = some (num ds.length)

structure Probing (p : Placement) (base : Address) (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Machine)
    (atPC : Address) (j : Nat) (ds : List Nat) (v : Word) (n : Nat) (s : Machine) : Prop
    extends Parsing p base l i d code initial atPC j ds s where
  value : s.regs.get? .x22 = some (v)
  idx : s.regs.get? .x7 = some (num n)
  arr : s.regs.get? .x6 = some (l.scratch.base + 13280#64)
  room : ds.length < 16

structure Choosing (p : Placement) (base : Address) (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Machine)
    (atPC : Address) (ds : List Nat) (n : Nat) (ys : List Selector) (s : Machine) : Prop
    extends Pinned p base l code initial atPC s where
  kept : Preserved l (ramView p initial) (ramView p s)
  valid : Valid ds
  cells : Distances l (ramView p s) ds
  picks : Choices l (ramView p s) ys
  bound : ys.length ≤ 16
  nDist : s.regs.get? .x20 = some (num ds.length)
  outCount : s.regs.get? .x21 = some (num ys.length)
  baseReg : s.regs.get? .x25 = some (num n)

def Wanted (_l : Layout) (s : Machine) (dist : Nat) :=
  s.regs.get? .x22 = some (num dist)

structure Scanning (p : Placement) (base : Address) (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Machine)
    (atPC : Address) (ds : List Nat) (n : Nat) (ys : List Selector) (dist j : Nat) (s : Machine) : Prop
    extends Choosing p base l i d code initial atPC ds n ys s where
  value : Wanted l s dist
  small : dist ≤ 256
  fit : j < 442
  peer : s.regs.get? .x23 = some (memberAt l j)
  remaining : s.regs.get? .x24 = some (num (442-j))

def Inv (p : Placement) (base : Address) (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Machine) : Phase → Machine → Prop
  | .entry, s => s = initial
  | .field, s => s = (pushState p initial base 13)
  | .present, s =>
    Pinned p base l code initial (sitePC base 17) s ∧
    Preserved l (ramView p initial) (ramView p s) ∧
    s.regs.get? .x10 = some (field l i.query)
  | .kind, s =>
    Pinned p base l code initial (sitePC base 18) s ∧
    Preserved l (ramView p initial) (ramView p s) ∧
    s.regs.get? .x10 = some (field l i.query) ∧
    field l i.query ≠ 0#64
  | .parse, s =>
    Pinned p base l code initial (sitePC base 22) s ∧
    Preserved l (ramView p initial) (ramView p s) ∧
    s.regs.get? .x9 = some (field l i.query)
  | .inspect j ds, s =>
    Parsing p base l i d code initial (sitePC base 33) j ds s
  | .item j ds z, s =>
    Parsing p base l i d code initial (sitePC base 34) j ds s ∧
    OnFindNode.Child i.query j z
  | .decode j ds z, s =>
    Parsing p base l i d code initial (sitePC base 40) j ds s ∧
    s.regs.get? .x11 = some ((if (scalar z).isSome then 1#64 else 0#64)) ∧
    (∀ v, scalar z = some v → s.regs.get? .x10 = some (v))
  | .range j ds v, s =>
    Parsing p base l i d code initial (sitePC base 41) j ds s ∧
    s.regs.get? .x10 = some (v)
  | .capacity j ds v, s =>
    Parsing p base l i d code initial (sitePC base 44) j ds s ∧
    s.regs.get? .x22 = some (v)
  | .probe j ds v n, s =>
    Probing p base l i d code initial (sitePC base 50) j ds v n s
  | .compare j ds v n, s =>
    Probing p base l i d code initial (sitePC base 51) j ds v n s ∧
    n < ds.length
  | .advance j ds v n, s =>
    Probing p base l i d code initial (sitePC base 55) j ds v n s
  | .insert j ds v, s =>
    Probing p base l i d code initial (sitePC base 57) j ds v ds.length s
  | .beginSelect ds, s =>
    Parsing p base l i d code initial (sitePC base 62) (limit i.query) ds s
  | .results ds n ys, s =>
    Choosing p base l i d code initial (sitePC base 64) ds n ys s
  | .room ds n ys, s =>
    Choosing p base l i d code initial (sitePC base 65) ds n ys s
  | .next ds n ys, s =>
    Choosing p base l i d code initial (sitePC base 67) ds n ys s ∧
    ys.length < 16
  | .self ds n ys, s =>
    Choosing p base l i d code initial (sitePC base 75) ds n ys s ∧
    ys.length < 16
  | .remote ds n ys dist, s =>
    Choosing p base l i d code initial (sitePC base 83) ds n ys s ∧
    Wanted l s dist ∧
    dist ≤ 256 ∧
    ys.length < 16
  | .scan ds n ys dist j, s =>
    Scanning p base l i d code initial (sitePC base 88) ds n ys dist j s
  | .marker ds n ys dist j, s =>
    Scanning p base l i d code initial (sitePC base 90) ds n ys dist j s ∧
    ys.length < 16
  | .live ds n ys dist j, s =>
    Scanning p base l i d code initial (sitePC base 93) ds n ys dist j s ∧
    ys.length < 16 ∧
    (i.table.slots j).marker = 1
  | .distance ds n ys dist j, s =>
    Scanning p base l i d code initial (sitePC base 95) ds n ys dist j s ∧
    ys.length < 16 ∧
    active i j
  | .matchId ds n ys dist j, s =>
    Scanning p base l i d code initial (sitePC base 99) ds n ys dist j s ∧
    ys.length < 16 ∧
    s.regs.get? .x10 = some (num (distance i j))
  | .put ds n ys dist j, s =>
    Scanning p base l i d code initial (sitePC base 100) ds n ys dist j s ∧
    ys.length < 16
  | .step ds n ys dist j, s =>
    Scanning p base l i d code initial (sitePC base 107) ds n ys dist j s
  | .done ds n ys, s =>
    Choosing p base l i d code initial (sitePC base 110) ds n ys s
  | .measure, s =>
    Pinned p base l code initial (sitePC base 111) s ∧
    s.regs.get? .x21 = some ((measure l i).hi) ∧
    NodesPack.InputAt l (measure l i) d (ramView p s) ∧
    Preserved l (ramView p initial) (ramView p s) ∧
    (∃ ys, selected i = some ys ∧ Choices l (ramView p s) ys)
  | .send, s =>
    Pinned p base l code initial (sitePC base 116) s ∧
    s.regs.get? .x21 = some ((response l i).hi) ∧
    s.regs.get? .x10 = some ((response l i).total) ∧
    NodesPack.InputAt l (response l i) d (ramView p s) ∧
    Preserved l (ramView p initial) (ramView p s) ∧
    (∃ ys, selected i = some ys ∧ Choices l (ramView p s) ys)
  | .leave, s =>
    Pinned p base l code initial (sitePC base 121) s ∧
    Outcome l i d (ramView p initial) (ramView p s)
  | .returned, s => Returned initial s ∧ Outcome l i d (ramView p initial) (ramView p s)

end Discv5.OnFindNode.RISCV64
