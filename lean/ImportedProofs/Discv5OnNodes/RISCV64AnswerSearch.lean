import ImportedProofs.Discv5OnNodes.RISCV64Answer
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

variable {alt : Input} {book' : LookupAdvance.Peers} {d' : SendMessage.Input} {other s' t' u u' : Machine}
variable {c' : Driver p base l alt book' d' code other}

theorem answer_find (same : AnswerPublic c c')
    (o : Start p base l i book d code initial) (o' : Start p base l alt book' d' code other)
    (h : Handoff p l code s u (childPC base .node_find) (sitePC base 24)) (h' : Handoff p l code s' u' (childPC base .node_find) (sitePC base 24))
    (arg : FindArgs l initial u) (arg' : FindArgs l other u')
    (before : ∃ r, Released l i book d code r (ramView p u))
    (before' : ∃ r, Released l alt book' d' code r (ramView p u'))
    (purpose : i.purpose = 2) :
    NodeFind.RISCV64.PublicEq p p u u' := by
  obtain ⟨r,data⟩ := before
  obtain ⟨r',data'⟩ := before'
  refine ⟨(by rw [NodeFind.RISCV64.stackPointer,NodeFind.RISCV64.stackPointer,h.sp,h'.sp]),(h.back.trans h'.back.symm),
    arg.context.trans arg'.context.symm,(arg.needle o).trans (same.keys.request.trans (arg'.needle o').symm),
    (arg.table data).trans (same.keys.nodes.trans (arg'.table data').symm),?_,
    (arg.result o data purpose).trans ((same.keys.matchPeer purpose).trans (arg'.result o' data' (same.keys.purpose.symm.trans purpose)).symm)⟩
  intro j small
  have left : (NodeFind.RISCV64.slotData p u j).marker = (i.peers j).marker := by
    unfold NodeFind.RISCV64.slotData
    rw [NodeFind.RISCV64.slotAddress,arg.table data,Nat.mul_comm]
    exact (data.table purpose j small).marker
  have right : (NodeFind.RISCV64.slotData p u' j).marker = (alt.peers j).marker := by
    unfold NodeFind.RISCV64.slotData
    rw [NodeFind.RISCV64.slotAddress,arg'.table data',Nat.mul_comm]
    exact (data'.table (same.keys.purpose.symm.trans purpose) j small).marker
  exact (congrArg (fun z => z != 0#8) left).trans
    ((same.keys.occupied purpose j small).trans (congrArg (fun z => z != 0#8) right.symm))

theorem answer_search (same : AnswerPublic c c')
    (o : Start p base l i book d code initial) (o' : Start p base l alt book' d' code other)
    (h : Handoff p l code s u (childPC base .candidate_find) (sitePC base 60)) (h' : Handoff p l code s' u' (childPC base .candidate_find) (sitePC base 60))
    (arg : SearchArgs l i.lookup.lookup initial u) (arg' : SearchArgs l alt.lookup.lookup other u')
    (before : ∃ r, Released l i book d code r (ramView p u))
    (before' : ∃ r, Released l alt book' d' code r (ramView p u'))
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0) :
    CandidateFind.RISCV64.PublicEq p p u u' := by
  obtain ⟨r,data⟩ := before
  obtain ⟨r',data'⟩ := before'
  have keys := same.keys.live purpose active
  have len : i.lookup.candidates.length = alt.lookup.candidates.length := by
    simpa only [List.length_map] using congrArg List.length keys.keys
  have pp := same.keys.purpose.symm.trans purpose
  have aa : alt.lookup.active ≠ 0 := by rw [← keys.active]; exact active
  have addr := arg'.lookup
  rw [← keys.slot] at addr
  have count := arg.count data purpose active
  refine ⟨(by rw [CandidateFind.RISCV64.stackPointer,CandidateFind.RISCV64.stackPointer,h.sp,h'.sp]),arg.lookup.trans addr.symm,
    (arg.needle o).trans (same.keys.request.trans (arg'.needle o').symm),
    count.trans (len.trans (arg'.count data' pp aa).symm),(h.back.trans h'.back.symm),?_,?_⟩
  · intro b small
    rw [CandidateFind.RISCV64.request,CandidateFind.RISCV64.request,arg.needle o,arg'.needle o']
    exact (data.request.id b small).trans ((congrFun same.keys.id b).trans (data'.request.id b small).symm)
  · intro b fit k small
    rw [count] at fit
    have hit := List.getElem?_eq_getElem fit
    let j : Fin 16 := ⟨b,Nat.lt_of_lt_of_le fit (data.layout.valid purpose active).1⟩
    have left := (((data.lookup purpose).live active).peer j _ hit).id k small
    have fit' := fit.trans_eq len
    have hit' := List.getElem?_eq_getElem fit'
    have id := (keys.at_index hit hit').1
    have right := (((data'.lookup pp).live aa).peer j _ hit').id k small
    rw [← keys.slot,← id] at right
    rw [LookupAdvance.candidate_address] at left right
    rw [CandidateFind.RISCV64.slotData,CandidateFind.RISCV64.slotData,arg.lookup,addr]
    exact left.trans right.symm

end Discv5.RequestEnd.RISCV64
