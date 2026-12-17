import ImportedProofs.Discv5RequestEnd.X86_64Stream
namespace Discv5.RequestEnd.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : LookupAdvance.Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupStart (borrow reserve own top Bounds SaveFrame)
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

def Inv (l : Layout) (i : Input) (book : LookupAdvance.Peers) (d : SendMessage.Input) (code : Address → Prop) (initial : Cpu) : Phase → Cpu → Prop
  | .entry, s => s = initial
  | .dispatch, s =>
    Pinned l code initial (sitePC initial.rip 12) s ∧ s.regs.r12 = (i.purpose.zeroExtend 64) ∧
    (∃ r, Released l i book d code r (byteView s.mem)) ∧
    Writes l (byteView initial.mem) (byteView s.mem) [cleared i]
  | .find, s =>
    Pinned l code initial (sitePC initial.rip 14) s ∧ i.purpose = 2 ∧
    (∃ r, Released l i book d code r (byteView s.mem)) ∧
    Writes l (byteView initial.mem) (byteView s.mem) [cleared i]
  | .check, s =>
    Pinned l code initial (sitePC initial.rip 17) s ∧ s.regs.rax = (nodeResult i) ∧ i.purpose = 2 ∧
    (∃ r, Released l i book d code r (byteView s.mem)) ∧
    Writes l (byteView initial.mem) (byteView s.mem) [cleared i]
  | .capture n, s =>
    Pinned l code initial (sitePC initial.rip 19) s ∧ s.regs.rax = (peerBase i n) ∧
    i.purpose = 2 ∧ peer i = some n ∧ (∃ r, Released l i book d code r (byteView s.mem)) ∧
    Writes l (byteView initial.mem) (byteView s.mem) [cleared i]
  | .good n, s =>
    Located l code initial (peerBase i n) (sitePC initial.rip 23) s ∧ i.success ≠ 0 ∧
    i.purpose = 2 ∧ peer i = some n ∧ i.nodes = l.state+2096 ∧
    Writes l (byteView initial.mem) (byteView s.mem) [cleared i,finished i n]
  | .bad n, s =>
    Located l code initial (peerBase i n) (sitePC initial.rip 26) s ∧ i.success = 0 ∧
    i.purpose = 2 ∧ peer i = some n ∧ i.nodes = l.state+2096 ∧
    Routing l i (byteView s.mem) ∧ (byteView s.mem).read8 (peerBase i n+107) = (i.peers n).failures ∧
    Writes l (byteView initial.mem) (byteView s.mem) [cleared i,finished i n]
  | .remove n, s =>
    Located l code initial (peerBase i n) (sitePC initial.rip 35) s ∧ i.success = 0 ∧ dropPeer (i.peers n) ∧
    i.purpose = 2 ∧ peer i = some n ∧ i.nodes = l.state+2096 ∧
    Routing l i (byteView s.mem) ∧
    Writes l (byteView initial.mem) (byteView s.mem) (cleared i :: finished i n :: failed i n)
  | .removed, s => Pinned l code initial (sitePC initial.rip 38) s ∧ Outcome l book d code (byteView initial.mem) (byteView s.mem) (reference i)
  | .lookup, s =>
    Pinned l code initial (sitePC initial.rip 39) s ∧ s.regs.r12 = (i.purpose.zeroExtend 64) ∧ i.purpose ≠ 2 ∧
    (∃ r, Released l i book d code r (byteView s.mem)) ∧
    Writes l (byteView initial.mem) (byteView s.mem) [cleared i]
  | .locate, s =>
    Pinned l code initial (sitePC initial.rip 41) s ∧ i.purpose = 1 ∧
    (∃ r, Released l i book d code r (byteView s.mem)) ∧
    Writes l (byteView initial.mem) (byteView s.mem) [cleared i]
  | .search, s =>
    Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.rip 47) s ∧ i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧
    (∃ r, Released l i book d code r (byteView s.mem)) ∧
    Writes l (byteView initial.mem) (byteView s.mem) [cleared i]
  | .found, s =>
    Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.rip 50) s ∧ s.regs.rax = (searchResult i) ∧
    i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧ (∃ r, Released l i book d code r (byteView s.mem)) ∧
    Writes l (byteView initial.mem) (byteView s.mem) [cleared i]
  | .respond n, s =>
    Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.rip 52) s ∧
    s.regs.rax = (Reference.CandidateFind.slotAddress i.lookupBase n) ∧
    i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧ candidate i = some n ∧
    (∃ r, Released l i book d code r (byteView s.mem)) ∧
    Writes l (byteView initial.mem) (byteView s.mem) [cleared i]
  | .advance a, s =>
    Located l code initial (lookupArea l (nextLookup i a).lookup).base (sitePC initial.rip 57) s ∧
    i.purpose = 1 ∧ i.lookup.active ≠ 0 ∧ candidate i = a ∧
    Launch l (nextLookup i a) book d code (byteView s.mem) ∧
    Writes l (byteView initial.mem) (byteView s.mem) (cleared i :: replies i a)
  | .leave, s => Pinned l code initial (sitePC initial.rip 60) s ∧ Outcome l book d code (byteView initial.mem) (byteView s.mem) (reference i)
  | .done, s => Returned initial s ∧ Outcome l book d code (byteView initial.mem) (byteView s.mem) (reference i) ∧
    ∀ q, code q → (byteView s.mem).read8 q = (byteView initial.mem).read8 q

end Discv5.RequestEnd.X86_64
