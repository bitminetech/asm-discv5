import ImportedProofs.Discv5OnPong.RISCV64Audit
noncomputable section

namespace Discv5.OnPong.RISCV64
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

def Inv (p : Placement) (base : Address) (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : Machine) : Phase → Machine → Prop
  | .entry, s => s = initial
  | .idSize, s =>
    Pinned p base l code initial (sitePC base 15) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    s.regs.get? .x10 = some l.scratch.base
  | .seqField, s =>
    Pinned p base l code initial (sitePC base 18) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    s.regs.get? .x10 = some l.scratch.base
  | .seqItem, s =>
    Pinned p base l code initial (sitePC base 20) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    s.regs.get? .x10 = some (field l i.query 1)
  | .seqTest, s =>
    Pinned p base l code initial (sitePC base 23) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    s.regs.get? .x11 = some (if (number i.query 1).isSome then 1#64 else 0#64) ∧
    (∀ v, number i.query 1 = some v → s.regs.get? .x10 = some v)
  | .saveSeq, s =>
    Pinned p base l code initial (sitePC base 24) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.get? .x10 = some (sequenceOf i)
  | .loadId, s =>
    Pinned p base l code initial (sitePC base 25) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.get? .x18 = some (sequenceOf i)
  | .identify, s =>
    Pinned p base l code initial (sitePC base 28) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x10 = some (identifier i)
  | .matchTest, s =>
    Pinned p base l code initial (sitePC base 33) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x10 = some (requestAddress l i)
  | .saveRequest, s =>
    Pinned p base l code initial (sitePC base 34) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x10 = some (record l (indexOf i)).base
  | .ipField, s =>
    Pinned p base l code initial (sitePC base 35) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base
  | .ipTest, s =>
    Pinned p base l code initial (sitePC base 38) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    s.regs.get? .x10 = some (ipRoot l i.query)
  | .ipKind, s =>
    Pinned p base l code initial (sitePC base 39) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    ipRoot l i.query ≠ 0#64 ∧
    s.regs.get? .x10 = some (ipRoot l i.query)
  | .four, s =>
    Pinned p base l code initial (sitePC base 43) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    ipRoot l i.query ≠ 0#64 ∧
    ipLength i.query ≠ none ∧
    s.regs.get? .x21 = some (ipRoot l i.query)
  | .sixteen, s =>
    Pinned p base l code initial (sitePC base 46) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    ipRoot l i.query ≠ 0#64 ∧
    ipLength i.query ≠ none ∧
    s.regs.get? .x21 = some (ipRoot l i.query) ∧
    s.regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) ∧
    octets i ≠ 4
  | .portField, s =>
    Pinned p base l code initial (sitePC base 48) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    Proper i ∧
    s.regs.get? .x21 = some (ipRoot l i.query) ∧
    s.regs.get? .x22 = some (BitVec.ofNat 64 (octets i))
  | .portItem, s =>
    Pinned p base l code initial (sitePC base 51) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    Proper i ∧
    s.regs.get? .x21 = some (ipRoot l i.query) ∧
    s.regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) ∧
    s.regs.get? .x10 = some (field l i.query 3)
  | .portTest, s =>
    Pinned p base l code initial (sitePC base 54) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    Proper i ∧
    s.regs.get? .x21 = some (ipRoot l i.query) ∧
    s.regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) ∧
    s.regs.get? .x11 = some (if (number i.query 3).isSome then 1#64 else 0#64) ∧
    (∀ v, number i.query 3 = some v → s.regs.get? .x10 = some v)
  | .portBound, s =>
    Pinned p base l code initial (sitePC base 55) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    Proper i ∧
    s.regs.get? .x21 = some (ipRoot l i.query) ∧
    s.regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) ∧
    number i.query 3 ≠ none ∧
    s.regs.get? .x10 = some (portOf i)
  | .reserve, s =>
    Pinned p base l code initial (sitePC base 58) s ∧
    Unchanged l (ramView p initial) (ramView p s) ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    Located l i.query (seen i) (ramView p initial) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.get? .x21 = some (ipRoot l i.query) ∧
    s.regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) ∧
    s.regs.get? .x23 = some (portOf i)
  | .room, s =>
    Pinned p base l code initial (sitePC base 62) s ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    Located l i.query (seen i) (ramView p initial) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.get? .x21 = some (ipRoot l i.query) ∧
    s.regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) ∧
    s.regs.get? .x23 = some (portOf i) ∧
    ((s.regs.get? .x10 = some (slot l d).base ∧ Reserved l d (ramView p initial) (ramView p s)) ∨ (s.regs.get? .x10 = some 0 ∧ ¬ (80 ≤ d.capacity - 24 - d.used) ∧ Unchanged l (ramView p initial) (ramView p s)))
  | .writePort, s =>
    Pinned p base l code initial (sitePC base 63) s ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    Located l i.query (seen i) (ramView p initial) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.get? .x21 = some (ipRoot l i.query) ∧
    s.regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) ∧
    s.regs.get? .x23 = some (portOf i) ∧
    s.regs.get? .x10 = some (slot l d).base ∧
    Reserved l d (ramView p initial) (ramView p s)
  | .version, s =>
    Pinned p base l code initial (sitePC base 65) s ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    Located l i.query (seen i) (ramView p initial) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.get? .x21 = some (ipRoot l i.query) ∧
    s.regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) ∧
    s.regs.get? .x20 = some (slot l d).base ∧
    (∃ m, Reserved l d (ramView p initial) m ∧ Patch l code (baseAt l d 16) (seen i).port m (ramView p s))
  | .payload, s =>
    Pinned p base l code initial (sitePC base 70) s ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    Located l i.query (seen i) (ramView p initial) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.get? .x21 = some (ipRoot l i.query) ∧
    s.regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) ∧
    s.regs.get? .x20 = some (slot l d).base ∧
    Addressed l d (seen i) (ramView p initial) (ramView p s) ∧
    EmptyIP l d (ramView p s)
  | .copyIP, s =>
    Pinned p base l code initial (sitePC base 76) s ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    Located l i.query (seen i) (ramView p initial) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.get? .x21 = some (ipRoot l i.query) ∧
    s.regs.get? .x22 = some (BitVec.ofNat 64 (octets i)) ∧
    s.regs.get? .x20 = some (slot l d).base ∧
    Addressed l d (seen i) (ramView p initial) (ramView p s) ∧
    EmptyIP l d (ramView p s) ∧
    s.regs.get? .x10 = some (baseAt l d 32) ∧
    s.regs.get? .x11 = some (addr l (ramView p s) (ipRoot l i.query))
  | .copyId, s =>
    Pinned p base l code initial (sitePC base 78) s ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    Located l i.query (seen i) (ramView p initial) ∧
    (seen i).bytes.length = octets i ∧
    s.regs.get? .x20 = some (slot l d).base ∧
    Filled l d (seen i) (ramView p initial) (ramView p s)
  | .retire, s =>
    Pinned p base l code initial (sitePC base 82) s ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base ∧
    Publication l i d (ramView p initial) (ramView p s)
  | .find, s =>
    Pinned p base l code initial (sitePC base 86) s ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    Closed l i d (indexOf i) (ramView p initial) (ramView p s) ∧
    s.regs.get? .x9 = some (record l (indexOf i)).base
  | .findTest, s =>
    Pinned p base l code initial (sitePC base 89) s ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    Closed l i d (indexOf i) (ramView p initial) (ramView p s) ∧
    s.regs.get? .x10 = some (foundAddress l i (indexOf i))
  | .compare, s =>
    Pinned p base l code initial (sitePC base 90) s ∧
    Selected i ∧
    s.regs.get? .x18 = some (sequenceOf i) ∧
    Closed l i d (indexOf i) (ramView p initial) (ramView p s) ∧
    found i (indexOf i) ≠ none ∧
    s.regs.get? .x10 = some (member l (peerOf i))
  | .request, s =>
    Pinned p base l code initial (sitePC base 93) s ∧
    Selected i ∧
    Closed l i d (indexOf i) (ramView p initial) (ramView p s) ∧
    refresh i (sequenceOf i) (indexOf i) = some (peerOf i) ∧
    s.regs.get? .x19 = some (member l (peerOf i))
  | .leave, s =>
    Pinned p base l code initial (sitePC base 99) s ∧
    Result l i d code (ramView p initial) (ramView p s)
  | .returned, s => Returned initial s ∧ Result l i d code (ramView p initial) (ramView p s)

end Discv5.OnPong.RISCV64
