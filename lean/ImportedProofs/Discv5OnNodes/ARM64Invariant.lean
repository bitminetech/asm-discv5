import ImportedProofs.Discv5OnNodes.Result
import ImportedProofs.Discv5OnNodes.ARM64FrameD
import ImportedProofs.Discv5OnNodes.ARM64Audit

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

open Reference.MsgField (subtreeRecords)

def Inv (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : State) : Phase → State → Prop
  | .entry, s => s = initial
  | .idSize, s =>
    Pinned l code initial (sitePC initial.pc 8) s ∧
    Unchanged l initial.mem s.mem ∧
    s.readReg64 (.gpr 0) = l.scratch.base
  | .totalField, s =>
    Pinned l code initial (sitePC initial.pc 11) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    s.readReg64 (.gpr 0) = l.scratch.base
  | .totalItem, s =>
    Pinned l code initial (sitePC initial.pc 13) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    s.readReg64 (.gpr 0) = (field l i.query 1)
  | .totalTest, s =>
    Pinned l code initial (sitePC initial.pc 16) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    s.readReg64 (.gpr 1) = (if (number i.query 1).isSome then 1#64 else 0#64) ∧
    (∀ v, number i.query 1 = some v → s.readReg64 (.gpr 0) = v)
  | .saveCount, s =>
    Pinned l code initial (sitePC initial.pc 17) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.readReg64 (.gpr 0) = (reported i)
  | .recordsField, s =>
    Pinned l code initial (sitePC initial.pc 18) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.readReg64 (.gpr 25) = (reported i)
  | .present, s =>
    Pinned l code initial (sitePC initial.pc 21) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.readReg64 (.gpr 25) = (reported i) ∧
    s.readReg64 (.gpr 0) = (field l i.query 2)
  | .kind, s =>
    Pinned l code initial (sitePC initial.pc 22) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.readReg64 (.gpr 25) = (reported i) ∧
    i.query.children[2]? ≠ none ∧
    s.readReg64 (.gpr 0) = (field l i.query 2)
  | .saveRoot, s =>
    Pinned l code initial (sitePC initial.pc 26) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    entries i.query ≠ none ∧
    s.readReg64 (.gpr 25) = (reported i) ∧
    s.readReg64 (.gpr 24) = (field l i.query 2)
  | .loadId, s =>
    Pinned l code initial (sitePC initial.pc 26) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    entries i.query ≠ none ∧
    s.readReg64 (.gpr 25) = (reported i) ∧
    s.readReg64 (.gpr 24) = (field l i.query 2)
  | .identify, s =>
    Pinned l code initial (sitePC initial.pc 29) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    entries i.query ≠ none ∧
    s.readReg64 (.gpr 25) = (reported i) ∧
    s.readReg64 (.gpr 24) = (field l i.query 2) ∧
    s.readReg64 (.gpr 0) = (identifier i)
  | .matchTest, s =>
    Pinned l code initial (sitePC initial.pc 34) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    entries i.query ≠ none ∧
    s.readReg64 (.gpr 25) = (reported i) ∧
    s.readReg64 (.gpr 24) = (field l i.query 2) ∧
    s.readReg64 (.gpr 0) = (requestAddress l i)
  | .select, s =>
    Pinned l code initial (sitePC initial.pc 35) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 25) = (reported i) ∧
    s.readReg64 (.gpr 24) = (field l i.query 2) ∧
    s.readReg64 (.gpr 0) = (record l (indexOf i)).base
  | .activate, s =>
    Pinned l code initial (sitePC initial.pc 40) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 25) = (reported i) ∧
    s.readReg64 (.gpr 24) = (field l i.query 2) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    (chosen i).purpose = 1 ∧
    s.readReg64 (.gpr 23) = 0#64
  | .prepare, s =>
    Pinned l code initial (sitePC initial.pc 53) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 25) = (reported i) ∧
    s.readReg64 (.gpr 24) = (field l i.query 2) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    s.readReg64 (.gpr 23) = (lookupAddr l i)
  | .inspect j, s =>
    Pinned l code initial (sitePC initial.pc 62) s ∧
    Scanned l i d code initial.mem (reader s) s.mem j ∧
    ScanRegs l i j s
  | .advance j _, s =>
    Pinned l code initial (sitePC initial.pc 64) s ∧
    Scanned l i d code initial.mem (reader s) s.mem j ∧
    ScanRegs l i j s ∧
    s.pstate = Discv5.Model.Closer.ARM64.compareFlags (num j) (num (stop i.query))
  | .visit j x, s =>
    Pinned l code initial (sitePC initial.pc 67) s ∧
    Scanned l i d code initial.mem (reader s) s.mem j ∧
    Visiting l i j (j + subtreeRecords x) s
  | .again j, s =>
    Pinned l code initial (sitePC initial.pc 88) s ∧
    Scanned l i d code initial.mem (reader s) s.mem j ∧
    ScanRegs l i j s
  | .known, s =>
    Pinned l code initial (sitePC initial.pc 89) s ∧
    Scanned l i d code initial.mem (reader s) s.mem ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    s.readReg64 (.gpr 25) = (reported i)
  | .setLimit, s =>
    Pinned l code initial (sitePC initial.pc 91) s ∧
    Scanned l i d code initial.mem (reader s) s.mem ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    s.readReg64 (.gpr 25) = (reported i) ∧
    (chosen i).total = 0
  | .increase, s =>
    Pinned l code initial (sitePC initial.pc 98) s ∧
    Limited l i d code initial.mem (reader s) s.mem ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    s.readReg64 (.gpr 9) = (num (limit (chosen i) (reported i)))
  | .retire, s =>
    Pinned l code initial (sitePC initial.pc 103) s ∧
    Counted l i d code initial.mem (reader s) s.mem ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    (response i).extend = none
  | .extend, s =>
    Pinned l code initial (sitePC initial.pc 108) s ∧
    Counted l i d code initial.mem (reader s) s.mem ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    (response i).extend = some (i.now + 1000)
  | .afterEnd, s =>
    Pinned l code initial (sitePC initial.pc 107) s ∧
    Result l i d code initial.mem s.mem
  | .leave, s =>
    Pinned l code initial (sitePC initial.pc 111) s ∧
    Result l i d code initial.mem s.mem
  | .returned, s => Returned initial s ∧ Result l i d code initial.mem s.mem

end Discv5.OnNodes.ARM64
