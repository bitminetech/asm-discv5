import ImportedProofs.Discv5RequestEnd.RISCV64Stream
noncomputable section

namespace Discv5.RequestEnd.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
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

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def Inv (p : Placement) (base : Address) (l : Layout) (i : Input) (book : LookupAdvance.Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : Machine) : Phase → Machine → Prop
  | .entry, s => s = initial
  | .dispatch, s =>
    Pinned p base l code initial (sitePC base 19) s ∧ s.regs.get? .x19 = some (i.purpose.zeroExtend 64) ∧
    (∃ r, Released l i book d code r (ramView p s)) ∧
    Writes l (ramView p initial) (ramView p s) [cleared i]
  | .find, s =>
    Pinned p base l code initial (sitePC base 21) s ∧ i.purpose = 2 ∧
    (∃ r, Released l i book d code r (ramView p s)) ∧
    Writes l (ramView p initial) (ramView p s) [cleared i]
  | .check, s =>
    Pinned p base l code initial (sitePC base 24) s ∧ s.regs.get? .x10 = some (nodeResult i) ∧ i.purpose = 2 ∧
    (∃ r, Released l i book d code r (ramView p s)) ∧
    Writes l (ramView p initial) (ramView p s) [cleared i]
  | .capture n, s =>
    Pinned p base l code initial (sitePC base 25) s ∧ s.regs.get? .x10 = some (peerBase i n) ∧
    i.purpose = 2 ∧ peer i = some n ∧ (∃ r, Released l i book d code r (ramView p s)) ∧
    Writes l (ramView p initial) (ramView p s) [cleared i]
  | .good n, s =>
    Located p base l code initial (peerBase i n) (sitePC base 28) s ∧ i.success ≠ 0 ∧
    i.purpose = 2 ∧ peer i = some n ∧ i.nodes = l.state+2096 ∧
    Writes l (ramView p initial) (ramView p s) [cleared i,finished i n]
  | .bad n, s =>
    Located p base l code initial (peerBase i n) (sitePC base 32) s ∧ i.success = 0 ∧
    i.purpose = 2 ∧ peer i = some n ∧ i.nodes = l.state+2096 ∧
    Routing l i (ramView p s) ∧ (ramView p s).read8 (peerBase i n+107) = (i.peers n).failures ∧
    Writes l (ramView p initial) (ramView p s) [cleared i,finished i n]
  | .remove n, s =>
    Located p base l code initial (peerBase i n) (sitePC base 41) s ∧ i.success = 0 ∧ dropPeer (i.peers n) ∧
    i.purpose = 2 ∧ peer i = some n ∧ i.nodes = l.state+2096 ∧
    Routing l i (ramView p s) ∧
    Writes l (ramView p initial) (ramView p s) (cleared i :: finished i n :: failed i n)
  | .removed, s => Pinned p base l code initial (sitePC base 44) s ∧ Outcome l book d code (ramView p initial) (ramView p s) (reference i)
  | .lookup, s =>
    Pinned p base l code initial (sitePC base 45) s ∧ s.regs.get? .x19 = some (i.purpose.zeroExtend 64) ∧ i.purpose ≠ 2 ∧
    (∃ r, Released l i book d code r (ramView p s)) ∧
    Writes l (ramView p initial) (ramView p s) [cleared i]
  | .locate, s =>
    Pinned p base l code initial (sitePC base 47) s ∧ i.purpose = 1 ∧
    (∃ r, Released l i book d code r (ramView p s)) ∧
    Writes l (ramView p initial) (ramView p s) [cleared i]
  | .search, s =>
    Located p base l code initial (lookupArea l i.lookup.lookup).base (sitePC base 57) s ∧ i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧
    (∃ r, Released l i book d code r (ramView p s)) ∧
    Writes l (ramView p initial) (ramView p s) [cleared i]
  | .found, s =>
    Located p base l code initial (lookupArea l i.lookup.lookup).base (sitePC base 60) s ∧ s.regs.get? .x10 = some (searchResult i) ∧
    i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧ (∃ r, Released l i book d code r (ramView p s)) ∧
    Writes l (ramView p initial) (ramView p s) [cleared i]
  | .respond n, s =>
    Located p base l code initial (lookupArea l i.lookup.lookup).base (sitePC base 61) s ∧
    s.regs.get? .x10 = some (Reference.CandidateFind.slotAddress i.lookupBase n) ∧
    i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧ candidate i = some n ∧
    (∃ r, Released l i book d code r (ramView p s)) ∧
    Writes l (ramView p initial) (ramView p s) [cleared i]
  | .advance a, s =>
    Located p base l code initial (lookupArea l (nextLookup i a).lookup).base (sitePC base 65) s ∧
    i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧ candidate i = a ∧
    Launch l (nextLookup i a) book d code (ramView p s) ∧
    Writes l (ramView p initial) (ramView p s) (cleared i :: replies i a)
  | .leave, s => Pinned p base l code initial (sitePC base 68) s ∧ Outcome l book d code (ramView p initial) (ramView p s) (reference i)
  | .done, s => Returned initial s ∧ Outcome l book d code (ramView p initial) (ramView p s) (reference i) ∧
    ∀ q, code q → (ramView p s).read8 q = (ramView p initial).read8 q

end Discv5.RequestEnd.RISCV64
