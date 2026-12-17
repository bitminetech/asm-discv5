import ImportedProofs.Discv5RequestEnd.ARM64Comparable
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

variable {c : Driver l i book d code initial}

variable {book' : LookupAdvance.Peers} {d' : SendMessage.Input} {other s' t' u u' : State}
variable {c' : Driver l i book' d' code other}

theorem find_public (same : Comparable c c')
    (o : Start l i book d code initial) (o' : Start l i book' d' code other)
    (h : Handoff l code s u (childPC initial.pc .node_find) (sitePC initial.pc 17)) (h' : Handoff l code s' u' (childPC other.pc .node_find) (sitePC other.pc 17))
    (arg : FindArgs l initial u) (arg' : FindArgs l other u')
    (before : ∃ r, Released l i book d code r u.mem)
    (before' : ∃ r, Released l i book' d' code r u'.mem)
    (purpose : i.purpose = 2) :
    NodeFind.ARM64.PublicEq u u' := by
  obtain ⟨r,data⟩ := before
  obtain ⟨r',data'⟩ := before'
  refine ⟨(h.pc.trans ((congrArg (fun z => (childPC z .node_find)) same.start).trans h'.pc.symm)),by simp only [NodeFind.ARM64.stack,h.sp,h'.sp],(h.back.trans ((congrArg (fun z => (sitePC z 17)) same.start).trans h'.back.symm)),
    arg.context.trans arg'.context.symm,(arg.needle o).trans (arg'.needle o').symm,
    (arg.table data).trans (arg'.table data').symm,?_,
    (arg.result o data purpose).trans (arg'.result o' data' purpose).symm⟩
  intro j small
  have left : (NodeFind.ARM64.slotData u j).marker = (i.peers j).marker := by
    unfold NodeFind.ARM64.slotData
    rw [NodeFind.ARM64.slotAddress,arg.table data,Nat.mul_comm]
    exact (data.table purpose j small).marker
  have right : (NodeFind.ARM64.slotData u' j).marker = (i.peers j).marker := by
    unfold NodeFind.ARM64.slotData
    rw [NodeFind.ARM64.slotAddress,arg'.table data',Nat.mul_comm]
    exact (data'.table purpose j small).marker
  exact congrArg (fun b => b != 0#8) (left.trans right.symm)

theorem remove_public (same : Comparable c c')
    (h : Handoff l code s u (childPC initial.pc .node_remove) (sitePC initial.pc 37)) (h' : Handoff l code s' u' (childPC other.pc .node_remove) (sitePC other.pc 37))
    (arg : RemoveArgs l (peerBase i n) u) (arg' : RemoveArgs l (peerBase i n) u')
    (baseAddr : i.nodes = l.state+2096)
    (data : Routing l i u.mem) (data' : Routing l i u'.mem) :
    Requirements.NodeRemove.ARM64.PublicEq u u' := by
  refine ⟨(h.pc.trans ((congrArg (fun z => (childPC z .node_remove)) same.start).trans h'.pc.symm)),
    arg.scratch.trans arg'.scratch.symm,arg.selected.trans arg'.selected.symm,
    (arg.table baseAddr data).trans (arg'.table baseAddr data').symm,
    (h.back.trans ((congrArg (fun z => (sitePC z 37)) same.start).trans h'.back.symm)),?_⟩
  intro b small
  exact (arg.routing baseAddr data b small).trans (arg'.routing baseAddr data' b small).symm

theorem search_public (same : Comparable c c')
    (o : Start l i book d code initial) (o' : Start l i book' d' code other)
    (h : Handoff l code s u (childPC initial.pc .candidate_find) (sitePC initial.pc 55)) (h' : Handoff l code s' u' (childPC other.pc .candidate_find) (sitePC other.pc 55))
    (arg : SearchArgs l i.lookup.lookup initial u) (arg' : SearchArgs l i.lookup.lookup other u')
    (before : ∃ r, Released l i book d code r u.mem)
    (before' : ∃ r, Released l i book' d' code r u'.mem)
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0) :
    CandidateFind.ARM64.PublicEq u u' := by
  obtain ⟨r,data⟩ := before
  obtain ⟨r',data'⟩ := before'
  have count := arg.count data purpose active
  refine ⟨(h.pc.trans ((congrArg (fun z => (childPC z .candidate_find)) same.start).trans h'.pc.symm)),(h.sp.trans h'.sp.symm),(h.back.trans ((congrArg (fun z => (sitePC z 55)) same.start).trans h'.back.symm)),arg.lookup.trans arg'.lookup.symm,
    (arg.needle o).trans (arg'.needle o').symm,
    count.trans (arg'.count data' purpose active).symm,?_,?_⟩
  · intro b small
    rw [CandidateFind.ARM64.request,CandidateFind.ARM64.request,arg.needle o,arg'.needle o']
    exact (data.request.id b small).trans (data'.request.id b small).symm
  · intro b fit k small
    rw [count] at fit
    have hit := List.getElem?_eq_getElem fit
    let j : Fin 16 := ⟨b,Nat.lt_of_lt_of_le fit (data.layout.valid purpose active).1⟩
    have left := (((data.lookup purpose).live active).peer j _ hit).id k small
    have right := (((data'.lookup purpose).live active).peer j _ hit).id k small
    rw [LookupAdvance.candidate_address] at left right
    rw [CandidateFind.ARM64.slotData,CandidateFind.ARM64.slotData,arg.lookup,arg'.lookup]
    exact left.trans right.symm

end Discv5.RequestEnd.ARM64
