import ImportedProofs.Discv5OnPong.X86_64Audit
namespace Discv5.OnPong.X86_64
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

def Inv (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Cpu) : Phase → Cpu → Prop
  | .entry, s => s = initial
  | .idSize, s =>
    Pinned l code initial (sitePC initial.rip 8) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    s.regs.rdi = l.scratch.base
  | .seqField, s =>
    Pinned l code initial (sitePC initial.rip 10) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    s.regs.rdi = l.scratch.base
  | .seqItem, s =>
    Pinned l code initial (sitePC initial.rip 12) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    s.regs.rax = (field l i.query 1)
  | .seqTest, s =>
    Pinned l code initial (sitePC initial.rip 15) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    s.regs.rdx = (if (number i.query 1).isSome then 1#64 else 0#64) ∧
    (∀ v, number i.query 1 = some v → s.regs.rax = v)
  | .saveSeq, s =>
    Pinned l code initial (sitePC initial.rip 17) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.rax = (sequenceOf i)
  | .loadId, s =>
    Pinned l code initial (sitePC initial.rip 18) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.rbp = (sequenceOf i)
  | .identify, s =>
    Pinned l code initial (sitePC initial.rip 21) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rax = (identifier i)
  | .matchTest, s =>
    Pinned l code initial (sitePC initial.rip 26) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rax = (requestAddress l i)
  | .saveRequest, s =>
    Pinned l code initial (sitePC initial.rip 28) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rax = (record l (indexOf i)).base
  | .ipField, s =>
    Pinned l code initial (sitePC initial.rip 29) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base
  | .ipTest, s =>
    Pinned l code initial (sitePC initial.rip 32) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    s.regs.rax = (ipRoot l i.query)
  | .ipKind, s =>
    Pinned l code initial (sitePC initial.rip 34) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    ipRoot l i.query ≠ 0#64 ∧
    s.regs.rax = (ipRoot l i.query)
  | .four, s =>
    Pinned l code initial (sitePC initial.rip 37) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    ipRoot l i.query ≠ 0#64 ∧
    ipLength i.query ≠ none ∧
    s.regs.r13 = (ipRoot l i.query)
  | .sixteen, s =>
    Pinned l code initial (sitePC initial.rip 40) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    ipRoot l i.query ≠ 0#64 ∧
    ipLength i.query ≠ none ∧
    s.regs.r13 = (ipRoot l i.query) ∧
    s.regs.r14 = (BitVec.ofNat 64 (octets i)) ∧
    octets i ≠ 4
  | .portField, s =>
    Pinned l code initial (sitePC initial.rip 42) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    Proper i ∧
    s.regs.r13 = (ipRoot l i.query) ∧
    s.regs.r14 = (BitVec.ofNat 64 (octets i))
  | .portItem, s =>
    Pinned l code initial (sitePC initial.rip 45) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    Proper i ∧
    s.regs.r13 = (ipRoot l i.query) ∧
    s.regs.r14 = (BitVec.ofNat 64 (octets i)) ∧
    s.regs.rax = (field l i.query 3)
  | .portTest, s =>
    Pinned l code initial (sitePC initial.rip 48) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    Proper i ∧
    s.regs.r13 = (ipRoot l i.query) ∧
    s.regs.r14 = (BitVec.ofNat 64 (octets i)) ∧
    s.regs.rdx = (if (number i.query 3).isSome then 1#64 else 0#64) ∧
    (∀ v, number i.query 3 = some v → s.regs.rax = v)
  | .portBound, s =>
    Pinned l code initial (sitePC initial.rip 50) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    Proper i ∧
    s.regs.r13 = (ipRoot l i.query) ∧
    s.regs.r14 = (BitVec.ofNat 64 (octets i)) ∧
    number i.query 3 ≠ none ∧
    s.regs.rax = (portOf i)
  | .reserve, s =>
    Pinned l code initial (sitePC initial.rip 52) s ∧
    Unchanged l (byteView initial.mem) (byteView s.mem) ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    Located l i.query (seen i) (byteView initial.mem) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.r13 = (ipRoot l i.query) ∧
    s.regs.r14 = (BitVec.ofNat 64 (octets i)) ∧
    s.regs.rax = (portOf i)
  | .room, s =>
    Pinned l code initial (sitePC initial.rip 57) s ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    Located l i.query (seen i) (byteView initial.mem) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.r13 = (ipRoot l i.query) ∧
    s.regs.r14 = (BitVec.ofNat 64 (octets i)) ∧
    (byteView s.mem).read64 (top l) = portOf i ∧
    ((s.regs.rax = (slot l d).base ∧ Reserved l d (byteView initial.mem) (byteView s.mem)) ∨ (s.regs.rax = 0 ∧ ¬ (80 ≤ d.capacity - 24 - d.used) ∧ Unchanged l (byteView initial.mem) (byteView s.mem)))
  | .writePort, s =>
    Pinned l code initial (sitePC initial.rip 59) s ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    Located l i.query (seen i) (byteView initial.mem) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.r13 = (ipRoot l i.query) ∧
    s.regs.r14 = (BitVec.ofNat 64 (octets i)) ∧
    (byteView s.mem).read64 (top l) = portOf i ∧
    s.regs.rax = (slot l d).base ∧
    Reserved l d (byteView initial.mem) (byteView s.mem)
  | .version, s =>
    Pinned l code initial (sitePC initial.rip 62) s ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    Located l i.query (seen i) (byteView initial.mem) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.r13 = (ipRoot l i.query) ∧
    s.regs.r14 = (BitVec.ofNat 64 (octets i)) ∧
    s.regs.r12 = (slot l d).base ∧
    (∃ m, Reserved l d (byteView initial.mem) m ∧ Patch l code (baseAt l d 16) (seen i).port m (byteView s.mem))
  | .payload, s =>
    Pinned l code initial (sitePC initial.rip 67) s ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    Located l i.query (seen i) (byteView initial.mem) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.r13 = (ipRoot l i.query) ∧
    s.regs.r14 = (BitVec.ofNat 64 (octets i)) ∧
    s.regs.r12 = (slot l d).base ∧
    Addressed l d (seen i) (byteView initial.mem) (byteView s.mem) ∧
    EmptyIP l d (byteView s.mem)
  | .copyIP, s =>
    Pinned l code initial (sitePC initial.rip 70) s ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    Located l i.query (seen i) (byteView initial.mem) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.r13 = (ipRoot l i.query) ∧
    s.regs.r14 = (BitVec.ofNat 64 (octets i)) ∧
    s.regs.r12 = (slot l d).base ∧
    Addressed l d (seen i) (byteView initial.mem) (byteView s.mem) ∧
    EmptyIP l d (byteView s.mem) ∧
    s.regs.rdi = (baseAt l d 32) ∧
    s.regs.rsi = (addr l (byteView s.mem) (ipRoot l i.query))
  | .copyId, s =>
    Pinned l code initial (sitePC initial.rip 72) s ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    Located l i.query (seen i) (byteView initial.mem) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.r12 = (slot l d).base ∧
    Filled l d (seen i) (byteView initial.mem) (byteView s.mem)
  | .retire, s =>
    Pinned l code initial (sitePC initial.rip 76) s ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    s.regs.rbx = (record l (indexOf i)).base ∧
    Publication l i d (byteView initial.mem) (byteView s.mem)
  | .find, s =>
    Pinned l code initial (sitePC initial.rip 80) s ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    Closed l i d (indexOf i) (byteView initial.mem) (byteView s.mem) ∧
    s.regs.rbx = (record l (indexOf i)).base
  | .findTest, s =>
    Pinned l code initial (sitePC initial.rip 83) s ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    Closed l i d (indexOf i) (byteView initial.mem) (byteView s.mem) ∧
    s.regs.rax = (foundAddress l i (indexOf i))
  | .compare, s =>
    Pinned l code initial (sitePC initial.rip 85) s ∧
    Selected i ∧
    s.regs.rbp = (sequenceOf i) ∧
    Closed l i d (indexOf i) (byteView initial.mem) (byteView s.mem) ∧
    found i (indexOf i) ≠ none ∧
    s.regs.rax = (member l (peerOf i))
  | .request, s =>
    Pinned l code initial (sitePC initial.rip 88) s ∧
    Selected i ∧
    Closed l i d (indexOf i) (byteView initial.mem) (byteView s.mem) ∧
    refresh i (sequenceOf i) (indexOf i) = some (peerOf i) ∧
    s.regs.r12 = (member l (peerOf i))
  | .leave, s =>
    Pinned l code initial (sitePC initial.rip 94) s ∧
    Result l i d code (byteView initial.mem) (byteView s.mem)
  | .returned, s => Returned initial s ∧ Result l i d code (byteView initial.mem) (byteView s.mem)

end Discv5.OnPong.X86_64
