import ImportedProofs.Discv5RequestEnd.ARM64Stream
namespace Discv5.RequestEnd.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def Inv (l : Layout) (i : Input) (book : LookupAdvance.Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : State) : Phase → State → Prop
  | .entry, s => s = initial
  | .dispatch, s =>
    Pinned l code initial (sitePC initial.pc 12) s ∧ s.readReg64 (.gpr 21) = (i.purpose.zeroExtend 64) ∧
    (∃ r, Released l i book d code r s.mem) ∧
    Writes l initial.mem s.mem [cleared i]
  | .find, s =>
    Pinned l code initial (sitePC initial.pc 14) s ∧ i.purpose = 2 ∧
    (∃ r, Released l i book d code r s.mem) ∧
    Writes l initial.mem s.mem [cleared i]
  | .check, s =>
    Pinned l code initial (sitePC initial.pc 17) s ∧ s.readReg64 (.gpr 0) = (nodeResult i) ∧ i.purpose = 2 ∧
    (∃ r, Released l i book d code r s.mem) ∧
    Writes l initial.mem s.mem [cleared i]
  | .capture n, s =>
    Pinned l code initial (sitePC initial.pc 18) s ∧ s.readReg64 (.gpr 0) = (peerBase i n) ∧
    i.purpose = 2 ∧ peer i = some n ∧ (∃ r, Released l i book d code r s.mem) ∧
    Writes l initial.mem s.mem [cleared i]
  | .good n, s =>
    Located l code initial (peerBase i n) (sitePC initial.pc 21) s ∧ i.success ≠ 0 ∧
    i.purpose = 2 ∧ peer i = some n ∧ i.nodes = l.state+2096 ∧
    Writes l initial.mem s.mem [cleared i,finished i n]
  | .bad n, s =>
    Located l code initial (peerBase i n) (sitePC initial.pc 25) s ∧ i.success = 0 ∧
    i.purpose = 2 ∧ peer i = some n ∧ i.nodes = l.state+2096 ∧
    Routing l i s.mem ∧ s.mem.read8 (peerBase i n+107) = (i.peers n).failures ∧
    Writes l initial.mem s.mem [cleared i,finished i n]
  | .remove n, s =>
    Located l code initial (peerBase i n) (sitePC initial.pc 34) s ∧ i.success = 0 ∧ dropPeer (i.peers n) ∧
    i.purpose = 2 ∧ peer i = some n ∧ i.nodes = l.state+2096 ∧
    Routing l i s.mem ∧
    Writes l initial.mem s.mem (cleared i :: finished i n :: failed i n)
  | .removed, s => Pinned l code initial (sitePC initial.pc 37) s ∧ Outcome l book d code initial.mem s.mem (reference i)
  | .lookup, s =>
    Pinned l code initial (sitePC initial.pc 38) s ∧ s.readReg64 (.gpr 21) = (i.purpose.zeroExtend 64) ∧ i.purpose ≠ 2 ∧
    (∃ r, Released l i book d code r s.mem) ∧
    Writes l initial.mem s.mem [cleared i]
  | .locate, s =>
    Pinned l code initial (sitePC initial.pc 40) s ∧ i.purpose = 1 ∧
    (∃ r, Released l i book d code r s.mem) ∧
    Writes l initial.mem s.mem [cleared i]
  | .search, s =>
    Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.pc 52) s ∧ i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧
    (∃ r, Released l i book d code r s.mem) ∧
    Writes l initial.mem s.mem [cleared i]
  | .found, s =>
    Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.pc 55) s ∧ s.readReg64 (.gpr 0) = (searchResult i) ∧
    i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧ (∃ r, Released l i book d code r s.mem) ∧
    Writes l initial.mem s.mem [cleared i]
  | .respond n, s =>
    Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.pc 56) s ∧
    s.readReg64 (.gpr 0) = (Reference.CandidateFind.slotAddress i.lookupBase n) ∧
    i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧ candidate i = some n ∧
    (∃ r, Released l i book d code r s.mem) ∧
    Writes l initial.mem s.mem [cleared i]
  | .advance a, s =>
    Located l code initial (lookupArea l (nextLookup i a).lookup).base (sitePC initial.pc 61) s ∧
    i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧ candidate i = a ∧
    Launch l (nextLookup i a) book d code s.mem ∧
    Writes l initial.mem s.mem (cleared i :: replies i a)
  | .leave, s => Pinned l code initial (sitePC initial.pc 64) s ∧ Outcome l book d code initial.mem s.mem (reference i)
  | .done, s => Returned initial s ∧ Outcome l book d code initial.mem s.mem (reference i) ∧
    ∀ q, code q → s.mem.read8 q = initial.mem.read8 q

end Discv5.RequestEnd.ARM64
