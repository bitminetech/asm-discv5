import ImportedProofs.Discv5OnPong.ARM64Audit
namespace Discv5.OnPong.ARM64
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

def Inv (l : Layout) (i : Input) (d : SendMessage.Input)
    (code : Address → Prop) (initial : State) : Phase → State → Prop
  | .entry, s => s = initial
  | .idSize, s =>
    Pinned l code initial (sitePC initial.pc 8) s ∧
    Unchanged l initial.mem s.mem ∧
    s.readReg64 (.gpr 0) = l.scratch.base
  | .seqField, s =>
    Pinned l code initial (sitePC initial.pc 11) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    s.readReg64 (.gpr 0) = l.scratch.base
  | .seqItem, s =>
    Pinned l code initial (sitePC initial.pc 13) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    s.readReg64 (.gpr 0) = (field l i.query 1)
  | .seqTest, s =>
    Pinned l code initial (sitePC initial.pc 16) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    s.readReg64 (.gpr 1) = (if (number i.query 1).isSome then 1#64 else 0#64) ∧
    (∀ v, number i.query 1 = some v → s.readReg64 (.gpr 0) = v)
  | .saveSeq, s =>
    Pinned l code initial (sitePC initial.pc 17) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.readReg64 (.gpr 0) = (sequenceOf i)
  | .loadId, s =>
    Pinned l code initial (sitePC initial.pc 18) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.readReg64 (.gpr 20) = (sequenceOf i)
  | .identify, s =>
    Pinned l code initial (sitePC initial.pc 21) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 0) = (identifier i)
  | .matchTest, s =>
    Pinned l code initial (sitePC initial.pc 26) s ∧
    Unchanged l initial.mem s.mem ∧
    i.id.length = 8 ∧
    number i.query 1 ≠ none ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 0) = (requestAddress l i)
  | .saveRequest, s =>
    Pinned l code initial (sitePC initial.pc 27) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 0) = (record l (indexOf i)).base
  | .ipField, s =>
    Pinned l code initial (sitePC initial.pc 28) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base
  | .ipTest, s =>
    Pinned l code initial (sitePC initial.pc 31) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    s.readReg64 (.gpr 0) = (ipRoot l i.query)
  | .ipKind, s =>
    Pinned l code initial (sitePC initial.pc 32) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    ipRoot l i.query ≠ 0#64 ∧
    s.readReg64 (.gpr 0) = (ipRoot l i.query)
  | .four, s =>
    Pinned l code initial (sitePC initial.pc 36) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    ipRoot l i.query ≠ 0#64 ∧
    ipLength i.query ≠ none ∧
    s.readReg64 (.gpr 23) = (ipRoot l i.query)
  | .sixteen, s =>
    Pinned l code initial (sitePC initial.pc 39) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    ipRoot l i.query ≠ 0#64 ∧
    ipLength i.query ≠ none ∧
    s.readReg64 (.gpr 23) = (ipRoot l i.query) ∧
    s.readReg64 (.gpr 24) = (BitVec.ofNat 64 (octets i)) ∧
    octets i ≠ 4
  | .portField, s =>
    Pinned l code initial (sitePC initial.pc 41) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    Proper i ∧
    s.readReg64 (.gpr 23) = (ipRoot l i.query) ∧
    s.readReg64 (.gpr 24) = (BitVec.ofNat 64 (octets i))
  | .portItem, s =>
    Pinned l code initial (sitePC initial.pc 44) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    Proper i ∧
    s.readReg64 (.gpr 23) = (ipRoot l i.query) ∧
    s.readReg64 (.gpr 24) = (BitVec.ofNat 64 (octets i)) ∧
    s.readReg64 (.gpr 0) = (field l i.query 3)
  | .portTest, s =>
    Pinned l code initial (sitePC initial.pc 47) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    Proper i ∧
    s.readReg64 (.gpr 23) = (ipRoot l i.query) ∧
    s.readReg64 (.gpr 24) = (BitVec.ofNat 64 (octets i)) ∧
    s.readReg64 (.gpr 1) = (if (number i.query 3).isSome then 1#64 else 0#64) ∧
    (∀ v, number i.query 3 = some v → s.readReg64 (.gpr 0) = v)
  | .portBound, s =>
    Pinned l code initial (sitePC initial.pc 48) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    Proper i ∧
    s.readReg64 (.gpr 23) = (ipRoot l i.query) ∧
    s.readReg64 (.gpr 24) = (BitVec.ofNat 64 (octets i)) ∧
    number i.query 3 ≠ none ∧
    s.readReg64 (.gpr 0) = (portOf i)
  | .reserve, s =>
    Pinned l code initial (sitePC initial.pc 51) s ∧
    Unchanged l initial.mem s.mem ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    Located l i.query (seen i) initial.mem ∧
    (seen i).bytes.length = octets i ∧
    s.readReg64 (.gpr 23) = (ipRoot l i.query) ∧
    s.readReg64 (.gpr 24) = (BitVec.ofNat 64 (octets i)) ∧
    s.readReg64 (.gpr 25) = (portOf i)
  | .room, s =>
    Pinned l code initial (sitePC initial.pc 55) s ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    Located l i.query (seen i) initial.mem ∧
    (seen i).bytes.length = octets i ∧
    s.readReg64 (.gpr 23) = (ipRoot l i.query) ∧
    s.readReg64 (.gpr 24) = (BitVec.ofNat 64 (octets i)) ∧
    s.readReg64 (.gpr 25) = (portOf i) ∧
    ((s.readReg64 (.gpr 0) = (slot l d).base ∧ Reserved l d initial.mem s.mem) ∨ (s.readReg64 (.gpr 0) = 0 ∧ ¬ (80 ≤ d.capacity - 24 - d.used) ∧ Unchanged l initial.mem s.mem))
  | .writePort, s =>
    Pinned l code initial (sitePC initial.pc 56) s ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    Located l i.query (seen i) initial.mem ∧
    (seen i).bytes.length = octets i ∧
    s.readReg64 (.gpr 23) = (ipRoot l i.query) ∧
    s.readReg64 (.gpr 24) = (BitVec.ofNat 64 (octets i)) ∧
    s.readReg64 (.gpr 25) = (portOf i) ∧
    s.readReg64 (.gpr 0) = (slot l d).base ∧
    Reserved l d initial.mem s.mem
  | .version, s =>
    Pinned l code initial (sitePC initial.pc 58) s ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    Located l i.query (seen i) initial.mem ∧
    (seen i).bytes.length = octets i ∧
    s.readReg64 (.gpr 23) = (ipRoot l i.query) ∧
    s.readReg64 (.gpr 24) = (BitVec.ofNat 64 (octets i)) ∧
    s.readReg64 (.gpr 22) = (slot l d).base ∧
    (∃ m, Reserved l d initial.mem m ∧ Patch l code (baseAt l d 16) (seen i).port m s.mem)
  | .payload, s =>
    Pinned l code initial (sitePC initial.pc 63) s ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    Located l i.query (seen i) initial.mem ∧
    (seen i).bytes.length = octets i ∧
    s.readReg64 (.gpr 23) = (ipRoot l i.query) ∧
    s.readReg64 (.gpr 24) = (BitVec.ofNat 64 (octets i)) ∧
    s.readReg64 (.gpr 22) = (slot l d).base ∧
    Addressed l d (seen i) initial.mem s.mem ∧
    EmptyIP l d s.mem
  | .copyIP, s =>
    Pinned l code initial (sitePC initial.pc 68) s ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    Located l i.query (seen i) initial.mem ∧
    (seen i).bytes.length = octets i ∧
    s.readReg64 (.gpr 23) = (ipRoot l i.query) ∧
    s.readReg64 (.gpr 24) = (BitVec.ofNat 64 (octets i)) ∧
    s.readReg64 (.gpr 22) = (slot l d).base ∧
    Addressed l d (seen i) initial.mem s.mem ∧
    EmptyIP l d s.mem ∧
    s.readReg64 (.gpr 0) = (baseAt l d 32) ∧
    s.readReg64 (.gpr 1) = (addr l s.mem (ipRoot l i.query))
  | .copyId, s =>
    Pinned l code initial (sitePC initial.pc 70) s ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    Located l i.query (seen i) initial.mem ∧
    (seen i).bytes.length = octets i ∧
    s.readReg64 (.gpr 22) = (slot l d).base ∧
    Filled l d (seen i) initial.mem s.mem
  | .retire, s =>
    Pinned l code initial (sitePC initial.pc 74) s ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base ∧
    Publication l i d initial.mem s.mem
  | .find, s =>
    Pinned l code initial (sitePC initial.pc 78) s ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    Closed l i d (indexOf i) initial.mem s.mem ∧
    s.readReg64 (.gpr 19) = (record l (indexOf i)).base
  | .findTest, s =>
    Pinned l code initial (sitePC initial.pc 81) s ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    Closed l i d (indexOf i) initial.mem s.mem ∧
    s.readReg64 (.gpr 0) = (foundAddress l i (indexOf i))
  | .compare, s =>
    Pinned l code initial (sitePC initial.pc 82) s ∧
    Selected i ∧
    s.readReg64 (.gpr 20) = (sequenceOf i) ∧
    Closed l i d (indexOf i) initial.mem s.mem ∧
    found i (indexOf i) ≠ none ∧
    s.readReg64 (.gpr 0) = (member l (peerOf i))
  | .request, s =>
    Pinned l code initial (sitePC initial.pc 86) s ∧
    Selected i ∧
    Closed l i d (indexOf i) initial.mem s.mem ∧
    refresh i (sequenceOf i) (indexOf i) = some (peerOf i) ∧
    s.readReg64 (.gpr 21) = (member l (peerOf i))
  | .leave, s =>
    Pinned l code initial (sitePC initial.pc 92) s ∧
    Result l i d code initial.mem s.mem
  | .returned, s => Returned initial s ∧ Result l i d code initial.mem s.mem

end Discv5.OnPong.ARM64
