import ImportedProofs.Discv5OnNodes.Result
import ImportedProofs.Discv5OnNodes.X86_64FrameD
import ImportedProofs.Discv5OnNodes.X86_64Audit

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

open Reference.MsgField (subtreeRecords)

def Inv (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Cpu) : Phase → Cpu → Prop
  | .entry, s => s = initial
  | .idSize, s =>
    Pinned l code initial (sitePC initial.rip 8) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    s.regs.rdi = l.scratch.base
  | .totalField, s =>
    Pinned l code initial (sitePC initial.rip 10) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    s.regs.rdi = l.scratch.base
  | .totalItem, s =>
    Pinned l code initial (sitePC initial.rip 12) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    s.regs.rax = (field l i.query 1)
  | .totalTest, s =>
    Pinned l code initial (sitePC initial.rip 15) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    s.regs.rdx = (if (number i.query 1).isSome then 1#64 else 0#64) ∧
    (∀ v, number i.query 1 = some v → s.regs.rax = v)
  | .saveCount, s =>
    Pinned l code initial (sitePC initial.rip 17) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.rax = (reported i)
  | .recordsField, s =>
    Pinned l code initial (sitePC initial.rip 18) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    (byteView s.mem).read64 (top l) = (reported i)
  | .present, s =>
    Pinned l code initial (sitePC initial.rip 21) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    (byteView s.mem).read64 (top l) = (reported i) ∧
    s.regs.rax = (field l i.query 2)
  | .kind, s =>
    Pinned l code initial (sitePC initial.rip 23) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    (byteView s.mem).read64 (top l) = (reported i) ∧
    i.query.children[2]? ≠ none ∧
    s.regs.rax = (field l i.query 2)
  | .saveRoot, s =>
    Pinned l code initial (sitePC initial.rip 25) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    entries i.query ≠ none ∧
    (byteView s.mem).read64 (top l) = (reported i) ∧
    s.regs.rax = (field l i.query 2)
  | .loadId, s =>
    Pinned l code initial (sitePC initial.rip 26) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    entries i.query ≠ none ∧
    (byteView s.mem).read64 (top l) = (reported i) ∧
    (byteView s.mem).read64 (top l+8#64) = (field l i.query 2)
  | .identify, s =>
    Pinned l code initial (sitePC initial.rip 29) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    entries i.query ≠ none ∧
    (byteView s.mem).read64 (top l) = (reported i) ∧
    (byteView s.mem).read64 (top l+8#64) = (field l i.query 2) ∧
    s.regs.rax = (identifier i)
  | .matchTest, s =>
    Pinned l code initial (sitePC initial.rip 34) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    entries i.query ≠ none ∧
    (byteView s.mem).read64 (top l) = (reported i) ∧
    (byteView s.mem).read64 (top l+8#64) = (field l i.query 2) ∧
    s.regs.rax = (requestAddress l i)
  | .select, s =>
    Pinned l code initial (sitePC initial.rip 36) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    (byteView s.mem).read64 (top l) = (reported i) ∧
    (byteView s.mem).read64 (top l+8#64) = (field l i.query 2) ∧
    s.regs.rax = (record l (indexOf i)).base
  | .activate, s =>
    Pinned l code initial (sitePC initial.rip 40) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    (byteView s.mem).read64 (top l) = (reported i) ∧
    (byteView s.mem).read64 (top l+8#64) = (field l i.query 2) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    (chosen i).purpose = 1 ∧
    s.regs.r14 = 0#64
  | .prepare, s =>
    Pinned l code initial (sitePC initial.rip 46) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    (byteView s.mem).read64 (top l) = (reported i) ∧
    (byteView s.mem).read64 (top l+8#64) = (field l i.query 2) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    s.regs.r14 = (lookupAddr l i)
  | .inspect j, s =>
    Pinned l code initial (sitePC initial.rip 55) s ∧
    Scanned l i d code (byteView initial.mem) (reader s) (byteView s.mem) j ∧
    ScanRegs l i j s
  | .advance j _, s =>
    Pinned l code initial (sitePC initial.rip 57) s ∧
    Scanned l i d code (byteView initial.mem) (reader s) (byteView s.mem) j ∧
    ScanRegs l i j s
  | .visit j x, s =>
    Pinned l code initial (sitePC initial.rip 61) s ∧
    Scanned l i d code (byteView initial.mem) (reader s) (byteView s.mem) j ∧
    Visiting l i j (j + subtreeRecords x) s
  | .again j, s =>
    Pinned l code initial (sitePC initial.rip 65) s ∧
    Scanned l i d code (byteView initial.mem) (reader s) (byteView s.mem) j ∧
    ScanRegs l i j s
  | .known, s =>
    Pinned l code initial (sitePC initial.rip 66) s ∧
    Scanned l i d code (byteView initial.mem) (reader s) (byteView s.mem) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    (byteView s.mem).read64 (top l) = (reported i)
  | .setLimit, s =>
    Pinned l code initial (sitePC initial.rip 69) s ∧
    Scanned l i d code (byteView initial.mem) (reader s) (byteView s.mem) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    (byteView s.mem).read64 (top l) = (reported i) ∧
    (chosen i).total = 0
  | .increase, s =>
    Pinned l code initial (sitePC initial.rip 77) s ∧
    Limited l i d code (byteView initial.mem) (reader s) (byteView s.mem) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    s.regs.rax = (num (limit (chosen i) (reported i)))
  | .retire, s =>
    Pinned l code initial (sitePC initial.rip 82) s ∧
    Counted l i d code (byteView initial.mem) (reader s) (byteView s.mem) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    (response i).extend = none
  | .extend, s =>
    Pinned l code initial (sitePC initial.rip 87) s ∧
    Counted l i d code (byteView initial.mem) (reader s) (byteView s.mem) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    (response i).extend = some (i.now + 1000)
  | .afterEnd, s =>
    Pinned l code initial (sitePC initial.rip 86) s ∧
    Result l i d code (byteView initial.mem) (byteView s.mem)
  | .leave, s =>
    Pinned l code initial (sitePC initial.rip 90) s ∧
    Result l i d code (byteView initial.mem) (byteView s.mem)
  | .returned, s => Returned initial s ∧ Result l i d code (byteView initial.mem) (byteView s.mem)

end Discv5.OnNodes.X86_64
