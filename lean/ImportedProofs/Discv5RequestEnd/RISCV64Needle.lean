import ImportedProofs.Discv5RequestEnd.RISCV64AdvancePost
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

variable {u : Machine} {r : Fin 32}

theorem FindArgs.needle (h : FindArgs l initial u) (o : Start p base l i book d code initial) :
    NodeFind.RISCV64.needle u = i.request := by
  rw [NodeFind.RISCV64.needle,h.second]; exact o.req

theorem FindArgs.context (h : FindArgs l initial u) :
    NodeFind.RISCV64.context u = l.scratch.base+8 := by
  rw [NodeFind.RISCV64.context,NodeFind.RISCV64.scratch,h.first]; rfl

theorem FindArgs.root (h : FindArgs l initial u)
    (data : Released l i book d code r (ramView p u)) :
    NodeFind.RISCV64.statePointer p u = l.state := by
  rw [NodeFind.RISCV64.statePointer,← view_word,h.context]
  exact data.state.data.state

theorem FindArgs.table (h : FindArgs l initial u)
    (data : Released l i book d code r (ramView p u)) :
    NodeFind.RISCV64.table p u = i.nodes := by
  rw [NodeFind.RISCV64.table,h.root data,data.layout.nodes]
  rfl

theorem FindArgs.result (h : FindArgs l initial u) (o : Start p base l i book d code initial)
    (data : Released l i book d code r (ramView p u)) (purpose : i.purpose = 2) :
    NodeFind.reference (NodeFind.RISCV64.slotData p u) (NodeFind.RISCV64.request p u) = peer i := by
  have slot (n : Nat) : NodeFind.RISCV64.slotAddress (NodeFind.RISCV64.table p u) n = peerBase i n := by
    rw [NodeFind.RISCV64.slotAddress,h.table data,Nat.mul_comm]
    rfl
  apply find_node
  · intro b small
    rw [NodeFind.RISCV64.request,h.needle o]
    exact data.request.id b small
  · intro n small
    unfold NodeFind.RISCV64.slotData
    rw [slot]
    exact (data.table purpose n small).marker
  · intro n small b bound
    change (ramView p u).read8 (NodeFind.RISCV64.slotAddress (NodeFind.RISCV64.table p u) n + 0#64 + BitVec.ofNat 64 b) = _
    rw [slot,BitVec.add_zero]
    exact (data.table purpose n small).id b bound

theorem SearchArgs.needle (h : SearchArgs l k initial u) (o : Start p base l i book d code initial) :
    CandidateFind.RISCV64.needle u = i.request := by
  rw [CandidateFind.RISCV64.needle,h.second]; exact o.req

theorem SearchArgs.lookup (h : SearchArgs l k initial u) :
    CandidateFind.RISCV64.lookup u = (lookupArea l k).base := by
  rw [CandidateFind.RISCV64.lookup,h.first]; rfl

theorem SearchArgs.count (h : SearchArgs l i.lookup.lookup initial u)
    (data : Released l i book d code r (ramView p u)) (purpose : i.purpose = 1)
    (active : i.lookup.active ≠ 0) :
    CandidateFind.RISCV64.count p u = i.lookup.candidates.length := by
  have fit := (data.layout.valid purpose active).1
  have size := ((data.lookup purpose).live active).header.size
  rw [CandidateFind.RISCV64.count,← view_word,CandidateFind.RISCV64.countAddress,h.lookup]
  change ((ramView p u).read64 ((lookupArea l i.lookup.lookup).base+48)).toNat = _
  rw [size,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem SearchArgs.result (h : SearchArgs l i.lookup.lookup initial u)
    (o : Start p base l i book d code initial) (data : Released l i book d code r (ramView p u))
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0) :
    Reference.CandidateFind.result (CandidateFind.RISCV64.lookup u) (CandidateFind.RISCV64.request p u)
      (CandidateFind.RISCV64.slotData p u) (CandidateFind.RISCV64.count p u) = searchResult i := by
  rw [Reference.CandidateFind.result,h.count data purpose active,h.lookup,← data.layout.lookup]
  suffices Reference.CandidateFind.find (CandidateFind.RISCV64.request p u)
      (CandidateFind.RISCV64.slotData p u) i.lookup.candidates.length = candidate i by
    rw [this]; rfl
  apply find_candidate
  · intro b small
    rw [CandidateFind.RISCV64.request,h.needle o]
    exact data.request.id b small
  · intro a peer hit b small
    have bound := List.getElem?_eq_some_iff.mp hit
    let j : Fin 16 := ⟨a,Nat.lt_of_lt_of_le bound.1 (data.layout.valid purpose active).1⟩
    have id := (((data.lookup purpose).live active).peer j peer hit).id b small
    rw [LookupAdvance.candidate_address] at id
    rw [CandidateFind.RISCV64.slotData,h.lookup]
    exact id

end Discv5.RequestEnd.RISCV64
