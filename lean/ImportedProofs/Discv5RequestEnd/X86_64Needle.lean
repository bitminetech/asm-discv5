import ImportedProofs.Discv5RequestEnd.X86_64AdvancePost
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

variable {u : Cpu} {r : Fin 32}

theorem FindArgs.needle (h : FindArgs l initial u) (o : Start l i book d code initial) :
    NodeFind.X86_64.needle u = i.request := by
  exact h.second.trans o.req

theorem FindArgs.context (h : FindArgs l initial u) :
    NodeFind.X86_64.context u = l.scratch.base+8 := by
  exact congrArg (· + 8#64) h.first

theorem FindArgs.root (h : FindArgs l initial u)
    (data : Released l i book d code r (byteView u.mem)) :
    u.mem.readSize .q (NodeFind.X86_64.context u) = l.state := by
  rw [byteView_read64,h.context]
  exact data.state.data.state

theorem FindArgs.table (h : FindArgs l initial u)
    (data : Released l i book d code r (byteView u.mem)) :
    NodeFind.X86_64.table u = i.nodes := by
  rw [NodeFind.X86_64.table,h.root data,data.layout.nodes]
  rfl

theorem FindArgs.result (h : FindArgs l initial u) (o : Start l i book d code initial)
    (data : Released l i book d code r (byteView u.mem)) (purpose : i.purpose = 2) :
    NodeFind.reference (NodeFind.X86_64.slotData u) (NodeFind.X86_64.request u) = peer i := by
  have slot (n : Nat) : NodeFind.X86_64.slotAddress (NodeFind.X86_64.table u) n = peerBase i n := by
    rw [NodeFind.X86_64.slotAddress,h.table data,Nat.mul_comm]
    rfl
  apply find_node
  · intro b small
    rw [NodeFind.X86_64.request,h.needle o]
    exact data.request.id b small
  · intro n small
    unfold NodeFind.X86_64.slotData
    rw [slot]
    exact (data.table purpose n small).marker
  · intro n small b bound
    change (byteView u.mem).read8 (NodeFind.X86_64.slotAddress (NodeFind.X86_64.table u) n + 0#64 + BitVec.ofNat 64 b) = _
    rw [slot,BitVec.add_zero]
    exact (data.table purpose n small).id b bound

theorem SearchArgs.needle (h : SearchArgs l k initial u) (o : Start l i book d code initial) :
    CandidateFind.X86_64.needle u = i.request := by
  exact h.second.trans o.req

theorem SearchArgs.lookup (h : SearchArgs l k initial u) :
    CandidateFind.X86_64.lookup u = (lookupArea l k).base := by
  exact h.first

theorem SearchArgs.count (h : SearchArgs l i.lookup.lookup initial u)
    (data : Released l i book d code r (byteView u.mem)) (purpose : i.purpose = 1)
    (active : i.lookup.active ≠ 0) :
    CandidateFind.X86_64.count u = i.lookup.candidates.length := by
  have fit := (data.layout.valid purpose active).1
  have size := ((data.lookup purpose).live active).header.size
  rw [CandidateFind.X86_64.count,byteView_read64,CandidateFind.X86_64.countAddress,h.lookup]
  change ((byteView u.mem).read64 ((lookupArea l i.lookup.lookup).base+48)).toNat = _
  rw [size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem SearchArgs.result (h : SearchArgs l i.lookup.lookup initial u)
    (o : Start l i book d code initial) (data : Released l i book d code r (byteView u.mem))
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0) :
    Reference.CandidateFind.result (CandidateFind.X86_64.lookup u) (CandidateFind.X86_64.request u)
      (CandidateFind.X86_64.slotData u) (CandidateFind.X86_64.count u) = searchResult i := by
  rw [Reference.CandidateFind.result,h.count data purpose active,h.lookup,← data.layout.lookup]
  suffices Reference.CandidateFind.find (CandidateFind.X86_64.request u)
      (CandidateFind.X86_64.slotData u) i.lookup.candidates.length = candidate i by
    rw [this]; rfl
  apply find_candidate
  · intro b small
    rw [CandidateFind.X86_64.request,h.needle o]
    exact data.request.id b small
  · intro a peer hit b small
    have bound := List.getElem?_eq_some_iff.mp hit
    let j : Fin 16 := ⟨a,Nat.lt_of_lt_of_le bound.1 (data.layout.valid purpose active).1⟩
    have id := (((data.lookup purpose).live active).peer j peer hit).id b small
    rw [LookupAdvance.candidate_address] at id
    rw [CandidateFind.X86_64.slotData,h.lookup]
    exact id

end Discv5.RequestEnd.X86_64
