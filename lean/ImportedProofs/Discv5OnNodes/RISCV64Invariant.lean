import ImportedProofs.Discv5OnNodes.Result
import ImportedProofs.Discv5OnNodes.RISCV64FrameD
import ImportedProofs.Discv5OnNodes.RISCV64Audit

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

open Reference.MsgField (subtreeRecords)

def Inv (p : Placement) (base : Address) (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Machine) : Phase → Machine → Prop
  | .entry, s => s = initial
  | .idSize, s =>
    Pinned p base l code initial (sitePC base 15) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    s.regs.get? .x10 = some l.scratch.base
  | .totalField, s =>
    Pinned p base l code initial (sitePC base 18) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    s.regs.get? .x10 = some l.scratch.base
  | .totalItem, s =>
    Pinned p base l code initial (sitePC base 20) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    s.regs.get? .x10 = some (field l i.query 1)
  | .totalTest, s =>
    Pinned p base l code initial (sitePC base 23) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    s.regs.get? .x11 = some (if (number i.query 1).isSome then 1#64 else 0#64) ∧
    (∀ v, number i.query 1 = some v → s.regs.get? .x10 = some v)
  | .saveCount, s =>
    Pinned p base l code initial (sitePC base 24) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.get? .x10 = some (reported i)
  | .recordsField, s =>
    Pinned p base l code initial (sitePC base 25) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.get? .x23 = some (reported i)
  | .present, s =>
    Pinned p base l code initial (sitePC base 28) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.get? .x23 = some (reported i) ∧
    s.regs.get? .x10 = some (field l i.query 2)
  | .kind, s =>
    Pinned p base l code initial (sitePC base 29) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.get? .x23 = some (reported i) ∧
    i.query.children[2]? ≠ none ∧
    s.regs.get? .x10 = some (field l i.query 2)
  | .saveRoot, s =>
    Pinned p base l code initial (sitePC base 33) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    entries i.query ≠ none ∧
    s.regs.get? .x23 = some (reported i) ∧
    s.regs.get? .x22 = some (field l i.query 2)
  | .loadId, s =>
    Pinned p base l code initial (sitePC base 33) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    entries i.query ≠ none ∧
    s.regs.get? .x23 = some (reported i) ∧
    s.regs.get? .x22 = some (field l i.query 2)
  | .identify, s =>
    Pinned p base l code initial (sitePC base 36) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    entries i.query ≠ none ∧
    s.regs.get? .x23 = some (reported i) ∧
    s.regs.get? .x22 = some (field l i.query 2) ∧
    s.regs.get? .x10 = some (identifier i)
  | .matchTest, s =>
    Pinned p base l code initial (sitePC base 41) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    entries i.query ≠ none ∧
    s.regs.get? .x23 = some (reported i) ∧
    s.regs.get? .x22 = some (field l i.query 2) ∧
    s.regs.get? .x10 = some (requestAddress l i)
  | .select, s =>
    Pinned p base l code initial (sitePC base 42) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x23 = some (reported i) ∧
    s.regs.get? .x22 = some (field l i.query 2) ∧
    s.regs.get? .x10 = some (record l (indexOf i)).base
  | .activate, s =>
    Pinned p base l code initial (sitePC base 47) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x23 = some (reported i) ∧
    s.regs.get? .x22 = some (field l i.query 2) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    (chosen i).purpose = 1 ∧
    s.regs.get? .x21 = some 0#64
  | .prepare, s =>
    Pinned p base l code initial (sitePC base 58) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x23 = some (reported i) ∧
    s.regs.get? .x22 = some (field l i.query 2) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    s.regs.get? .x21 = some (lookupAddr l i)
  | .inspect j, s =>
    Pinned p base l code initial (sitePC base 68) s ∧
    Scanned l i d code (ramView p initial) (reader p s) (ramView p s) j ∧
    ScanRegs l i j s
  | .advance j _, s =>
    Pinned p base l code initial (sitePC base 69) s ∧
    Scanned l i d code (ramView p initial) (reader p s) (ramView p s) j ∧
    ScanRegs l i j s
  | .visit j x, s =>
    Pinned p base l code initial (sitePC base 73) s ∧
    Scanned l i d code (ramView p initial) (reader p s) (ramView p s) j ∧
    Visiting l i j (j + subtreeRecords x) s
  | .again j, s =>
    Pinned p base l code initial (sitePC base 93) s ∧
    Scanned l i d code (ramView p initial) (reader p s) (ramView p s) j ∧
    ScanRegs l i j s
  | .known, s =>
    Pinned p base l code initial (sitePC base 94) s ∧
    Scanned l i d code (ramView p initial) (reader p s) (ramView p s) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    s.regs.get? .x23 = some (reported i)
  | .setLimit, s =>
    Pinned p base l code initial (sitePC base 96) s ∧
    Scanned l i d code (ramView p initial) (reader p s) (ramView p s) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    s.regs.get? .x23 = some (reported i) ∧
    (chosen i).total = 0
  | .increase, s =>
    Pinned p base l code initial (sitePC base 102) s ∧
    Limited l i d code (ramView p initial) (reader p s) (ramView p s) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    s.regs.get? .x5 = some (num (limit (chosen i) (reported i)))
  | .retire, s =>
    Pinned p base l code initial (sitePC base 106) s ∧
    Counted l i d code (ramView p initial) (reader p s) (ramView p s) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    (response i).extend = none
  | .extend, s =>
    Pinned p base l code initial (sitePC base 111) s ∧
    Counted l i d code (ramView p initial) (reader p s) (ramView p s) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    (response i).extend = some (i.now + 1000)
  | .afterEnd, s =>
    Pinned p base l code initial (sitePC base 110) s ∧
    Result l i d code (ramView p initial) (ramView p s)
  | .leave, s =>
    Pinned p base l code initial (sitePC base 114) s ∧
    Result l i d code (ramView p initial) (ramView p s)
  | .returned, s => Returned initial s ∧ Result l i d code (ramView p initial) (ramView p s)

end Discv5.OnNodes.RISCV64
