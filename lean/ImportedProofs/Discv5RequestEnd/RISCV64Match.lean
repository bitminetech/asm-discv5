import ImportedProofs.Discv5RequestEnd.RISCV64Comparable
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

variable {c : Driver p base l i book d code initial}

variable {book' : LookupAdvance.Peers} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l i book' d' code other}

theorem find_public (_same : Comparable c c')
    (o : Start p base l i book d code initial) (o' : Start p base l i book' d' code other)
    (h : Handoff p l code s u (childPC base .node_find) (sitePC base 24)) (h' : Handoff p l code s' u' (childPC base .node_find) (sitePC base 24))
    (arg : FindArgs l initial u) (arg' : FindArgs l other u')
    (before : ∃ r, Released l i book d code r (ramView p u))
    (before' : ∃ r, Released l i book' d' code r (ramView p u'))
    (purpose : i.purpose = 2) :
    NodeFind.RISCV64.PublicEq p p u u' := by
  obtain ⟨r,data⟩ := before
  obtain ⟨r',data'⟩ := before'
  refine ⟨(by rw [NodeFind.RISCV64.stackPointer,NodeFind.RISCV64.stackPointer,h.sp,h'.sp]),(h.back.trans h'.back.symm),
    arg.context.trans arg'.context.symm,(arg.needle o).trans (arg'.needle o').symm,
    (arg.table data).trans (arg'.table data').symm,?_,
    (arg.result o data purpose).trans (arg'.result o' data' purpose).symm⟩
  intro j small
  have left : (NodeFind.RISCV64.slotData p u j).marker = (i.peers j).marker := by
    unfold NodeFind.RISCV64.slotData
    rw [NodeFind.RISCV64.slotAddress,arg.table data,Nat.mul_comm]
    exact (data.table purpose j small).marker
  have right : (NodeFind.RISCV64.slotData p u' j).marker = (i.peers j).marker := by
    unfold NodeFind.RISCV64.slotData
    rw [NodeFind.RISCV64.slotAddress,arg'.table data',Nat.mul_comm]
    exact (data'.table purpose j small).marker
  exact congrArg (fun b => b != 0#8) (left.trans right.symm)

theorem remove_public (_same : Comparable c c')
    (h : Handoff p l code s u (childPC base .node_remove) (sitePC base 44)) (h' : Handoff p l code s' u' (childPC base .node_remove) (sitePC base 44))
    (arg : RemoveArgs l (peerBase i n) u) (arg' : RemoveArgs l (peerBase i n) u')
    (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i (ramView p u)) (data' : Routing l i (ramView p u')) :
    Requirements.NodeRemove.RISCV64.PublicEq (removalMap p) (removalMap p) u u' := by
  refine ⟨by rw [Model.NodeRemove.RISCV64.pc,Model.NodeRemove.RISCV64.pc,h.pc,h'.pc],
    arg.scratch.trans arg'.scratch.symm,arg.selected.trans arg'.selected.symm,
    (arg.table baseAddr data).trans (arg'.table baseAddr data').symm,
    (h.back.trans h'.back.symm),?_⟩
  intro b small
  exact (arg.routing baseAddr data b small).trans (arg'.routing baseAddr data' b small).symm

theorem search_public (_same : Comparable c c')
    (o : Start p base l i book d code initial) (o' : Start p base l i book' d' code other)
    (h : Handoff p l code s u (childPC base .candidate_find) (sitePC base 60)) (h' : Handoff p l code s' u' (childPC base .candidate_find) (sitePC base 60))
    (arg : SearchArgs l i.lookup.lookup initial u) (arg' : SearchArgs l i.lookup.lookup other u')
    (before : ∃ r, Released l i book d code r (ramView p u))
    (before' : ∃ r, Released l i book' d' code r (ramView p u'))
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0) :
    CandidateFind.RISCV64.PublicEq p p u u' := by
  obtain ⟨r,data⟩ := before
  obtain ⟨r',data'⟩ := before'
  have count := arg.count data purpose active
  refine ⟨(by rw [CandidateFind.RISCV64.stackPointer,CandidateFind.RISCV64.stackPointer,h.sp,h'.sp]),arg.lookup.trans arg'.lookup.symm,
    (arg.needle o).trans (arg'.needle o').symm,
    count.trans (arg'.count data' purpose active).symm,(h.back.trans h'.back.symm),?_,?_⟩
  · intro b small
    rw [CandidateFind.RISCV64.request,CandidateFind.RISCV64.request,arg.needle o,arg'.needle o']
    exact (data.request.id b small).trans (data'.request.id b small).symm
  · intro b fit k small
    rw [count] at fit
    have hit := List.getElem?_eq_getElem fit
    let j : Fin 16 := ⟨b,Nat.lt_of_lt_of_le fit (data.layout.valid purpose active).1⟩
    have left := (((data.lookup purpose).live active).peer j _ hit).id k small
    have right := (((data'.lookup purpose).live active).peer j _ hit).id k small
    rw [LookupAdvance.candidate_address] at left right
    rw [CandidateFind.RISCV64.slotData,CandidateFind.RISCV64.slotData,arg.lookup,arg'.lookup]
    exact left.trans right.symm

end Discv5.RequestEnd.RISCV64
