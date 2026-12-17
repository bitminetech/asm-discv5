import ImportedProofs.Discv5OnFindNode.Indexing
import ImportedProofs.Discv5OnFindNode.X86_64ParseFrame
import ImportedProofs.Discv5OnFindNode.X86_64UniqueFrame
import ImportedProofs.Discv5OnFindNode.X86_64SelectFrame
import ImportedProofs.Discv5OnFindNode.X86_64ScanFrame
import ImportedProofs.Discv5OnFindNode.X86_64Opening
import ImportedProofs.Discv5OnFindNode.X86_64Spill
import ImportedProofs.Discv5OnFindNode.X86_64Packing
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

structure Parsing (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Cpu)
    (atPC : Address) (j : Nat) (ds : List Nat) (s : Cpu) : Prop
    extends Pinned l code initial atPC s where
  kept : Preserved l (byteView initial.mem) (byteView s.mem)
  valid : Valid ds
  cells : Distances l (byteView s.mem) ds
  ix : s.regs.rbx = num j
  limitReg : s.regs.rbp = num (limit i.query)
  baseReg : s.regs.r14 = origin l i.query
  nDist : s.regs.r12 = num ds.length

structure Probing (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Cpu)
    (atPC : Address) (j : Nat) (ds : List Nat) (v : Word) (n : Nat) (s : Cpu) : Prop
    extends Parsing l i d code initial atPC j ds s where
  value : s.regs.rax = v
  idx : s.regs.rcx = num n
  room : ds.length < 16

structure Choosing (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Cpu)
    (atPC : Address) (ds : List Nat) (n : Nat) (ys : List Selector) (s : Cpu) : Prop
    extends Pinned l code initial atPC s where
  kept : Preserved l (byteView initial.mem) (byteView s.mem)
  valid : Valid ds
  cells : Distances l (byteView s.mem) ds
  picks : Choices l (byteView s.mem) ys
  bound : ys.length ≤ 16
  nDist : s.regs.r12 = num ds.length
  outCount : s.regs.r13 = num ys.length
  baseReg : s.regs.r14 = num n

def Wanted (l : Layout) (s : Cpu) (dist : Nat) :=
  s.mem.readSize .q (top l) = num dist

structure Scanning (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Cpu)
    (atPC : Address) (ds : List Nat) (n : Nat) (ys : List Selector) (dist j : Nat) (s : Cpu) : Prop
    extends Choosing l i d code initial atPC ds n ys s where
  value : Wanted l s dist
  small : dist ≤ 256
  fit : j < 442
  peer : s.regs.rbx = memberAt l j
  remaining : s.regs.rbp = num (442-j)

def Inv (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Cpu) : Phase → Cpu → Prop
  | .entry, s => s = initial
  | .field, s => s = (frameState initial)
  | .present, s =>
    Pinned l code initial (sitePC initial.rip 10) s ∧
    Preserved l (byteView initial.mem) (byteView s.mem) ∧
    s.regs.rax = field l i.query
  | .kind, s =>
    Pinned l code initial (sitePC initial.rip 12) s ∧
    Preserved l (byteView initial.mem) (byteView s.mem) ∧
    s.regs.rax = field l i.query ∧
    field l i.query ≠ 0#64
  | .parse, s =>
    Pinned l code initial (sitePC initial.rip 14) s ∧
    Preserved l (byteView initial.mem) (byteView s.mem) ∧
    s.regs.rax = field l i.query
  | .inspect j ds, s =>
    Parsing l i d code initial (sitePC initial.rip 23) j ds s
  | .item j ds z, s =>
    Parsing l i d code initial (sitePC initial.rip 25) j ds s ∧
    OnFindNode.Child i.query j z
  | .decode j ds z, s =>
    Parsing l i d code initial (sitePC initial.rip 31) j ds s ∧
    s.regs.rdx = (if (scalar z).isSome then 1#64 else 0#64) ∧
    (∀ v, scalar z = some v → s.regs.rax = v)
  | .range j ds v, s =>
    Parsing l i d code initial (sitePC initial.rip 33) j ds s ∧
    s.regs.rax = v
  | .capacity j ds v, s =>
    Parsing l i d code initial (sitePC initial.rip 35) j ds s ∧
    s.regs.rax = v
  | .probe j ds v n, s =>
    Probing l i d code initial (sitePC initial.rip 38) j ds v n s
  | .compare j ds v n, s =>
    Probing l i d code initial (sitePC initial.rip 40) j ds v n s ∧
    n < ds.length
  | .advance j ds v n, s =>
    Probing l i d code initial (sitePC initial.rip 42) j ds v n s
  | .insert j ds v, s =>
    Probing l i d code initial (sitePC initial.rip 44) j ds v ds.length s
  | .beginSelect ds, s =>
    Parsing l i d code initial (sitePC initial.rip 47) (limit i.query) ds s
  | .results ds n ys, s =>
    Choosing l i d code initial (sitePC initial.rip 49) ds n ys s
  | .room ds n ys, s =>
    Choosing l i d code initial (sitePC initial.rip 51) ds n ys s
  | .next ds n ys, s =>
    Choosing l i d code initial (sitePC initial.rip 53) ds n ys s ∧
    ys.length < 16
  | .self ds n ys, s =>
    Choosing l i d code initial (sitePC initial.rip 58) ds n ys s ∧
    ys.length < 16
  | .remote ds n ys dist, s =>
    Choosing l i d code initial (sitePC initial.rip 61) ds n ys s ∧
    Wanted l s dist ∧
    dist ≤ 256 ∧
    ys.length < 16
  | .scan ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.rip 64) ds n ys dist j s
  | .marker ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.rip 66) ds n ys dist j s ∧
    ys.length < 16
  | .live ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.rip 68) ds n ys dist j s ∧
    ys.length < 16 ∧
    (i.table.slots j).marker = 1
  | .distance ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.rip 70) ds n ys dist j s ∧
    ys.length < 16 ∧
    active i j
  | .matchId ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.rip 74) ds n ys dist j s ∧
    ys.length < 16 ∧
    s.regs.rax = num (distance i j)
  | .put ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.rip 76) ds n ys dist j s ∧
    ys.length < 16
  | .step ds n ys dist j, s =>
    Scanning l i d code initial (sitePC initial.rip 78) ds n ys dist j s
  | .done ds n ys, s =>
    Choosing l i d code initial (sitePC initial.rip 81) ds n ys s
  | .measure, s =>
    Pinned l code initial (sitePC initial.rip 82) s ∧
    s.regs.r13 = (measure l i).hi ∧
    NodesPack.InputAt l (measure l i) d (byteView s.mem) ∧
    Preserved l (byteView initial.mem) (byteView s.mem) ∧
    (∃ ys, selected i = some ys ∧ Choices l (byteView s.mem) ys)
  | .send, s =>
    Pinned l code initial (sitePC initial.rip 87) s ∧
    s.regs.r13 = (response l i).hi ∧
    s.regs.rax = (response l i).total ∧
    NodesPack.InputAt l (response l i) d (byteView s.mem) ∧
    Preserved l (byteView initial.mem) (byteView s.mem) ∧
    (∃ ys, selected i = some ys ∧ Choices l (byteView s.mem) ys)
  | .leave, s =>
    Pinned l code initial (sitePC initial.rip 92) s ∧
    Outcome l i d (byteView initial.mem) (byteView s.mem)
  | .returned, s => Returned initial s ∧ Outcome l i d (byteView initial.mem) (byteView s.mem)

end Discv5.OnFindNode.X86_64
