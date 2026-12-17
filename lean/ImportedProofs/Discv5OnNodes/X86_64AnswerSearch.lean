import ImportedProofs.Discv5OnNodes.X86_64Answer
import ImportedProofs.Discv5RequestEnd.X86_64Comparable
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

variable {c : Driver l i book d code initial}

variable {alt : Input} {book' : LookupAdvance.Peers} {d' : SendMessage.Input} {other s' t' u u' : Cpu}
variable {c' : Driver l alt book' d' code other}

theorem answer_find (same : AnswerPublic c c')
    (o : Start l i book d code initial) (o' : Start l alt book' d' code other)
    (h : Handoff l code s u (childPC initial.rip .node_find) (sitePC initial.rip 17)) (h' : Handoff l code s' u' (childPC other.rip .node_find) (sitePC other.rip 17))
    (arg : FindArgs l initial u) (arg' : FindArgs l other u')
    (before : ∃ r, Released l i book d code r (byteView u.mem))
    (before' : ∃ r, Released l alt book' d' code r (byteView u'.mem))
    (purpose : i.purpose = 2) :
    NodeFind.X86_64.PublicEq u u' := by
  obtain ⟨r,data⟩ := before
  obtain ⟨r',data'⟩ := before'
  refine ⟨(h.pc.trans ((congrArg (fun z => (childPC z .node_find)) same.start).trans h'.pc.symm)),(h.sp.trans h'.sp.symm),(h.back.trans ((congrArg (fun z => (sitePC z 17)) same.start).trans h'.back.symm)),
    arg.context.trans arg'.context.symm,(arg.needle o).trans (same.keys.request.trans (arg'.needle o').symm),
    (arg.table data).trans (same.keys.nodes.trans (arg'.table data').symm),?_,
    (arg.result o data purpose).trans ((same.keys.matchPeer purpose).trans (arg'.result o' data' (same.keys.purpose.symm.trans purpose)).symm)⟩
  intro j small
  have left : (NodeFind.X86_64.slotData u j).marker = (i.peers j).marker := by
    unfold NodeFind.X86_64.slotData
    rw [NodeFind.X86_64.slotAddress,arg.table data,Nat.mul_comm]
    exact (data.table purpose j small).marker
  have right : (NodeFind.X86_64.slotData u' j).marker = (alt.peers j).marker := by
    unfold NodeFind.X86_64.slotData
    rw [NodeFind.X86_64.slotAddress,arg'.table data',Nat.mul_comm]
    exact (data'.table (same.keys.purpose.symm.trans purpose) j small).marker
  exact (congrArg (fun z => z != 0#8) left).trans
    ((same.keys.occupied purpose j small).trans (congrArg (fun z => z != 0#8) right.symm))

theorem answer_search (same : AnswerPublic c c')
    (o : Start l i book d code initial) (o' : Start l alt book' d' code other)
    (h : Handoff l code s u (childPC initial.rip .candidate_find) (sitePC initial.rip 50)) (h' : Handoff l code s' u' (childPC other.rip .candidate_find) (sitePC other.rip 50))
    (arg : SearchArgs l i.lookup.lookup initial u) (arg' : SearchArgs l alt.lookup.lookup other u')
    (before : ∃ r, Released l i book d code r (byteView u.mem))
    (before' : ∃ r, Released l alt book' d' code r (byteView u'.mem))
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0) :
    CandidateFind.X86_64.PublicEq u u' := by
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
  refine ⟨(h.pc.trans ((congrArg (fun z => (childPC z .candidate_find)) same.start).trans h'.pc.symm)),(h.sp.trans h'.sp.symm),(h.back.trans ((congrArg (fun z => (sitePC z 50)) same.start).trans h'.back.symm)),arg.lookup.trans addr.symm,
    (arg.needle o).trans (same.keys.request.trans (arg'.needle o').symm),
    count.trans (len.trans (arg'.count data' pp aa).symm),?_,?_⟩
  · intro b small
    rw [CandidateFind.X86_64.request,CandidateFind.X86_64.request,arg.needle o,arg'.needle o']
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
    rw [CandidateFind.X86_64.slotData,CandidateFind.X86_64.slotData,arg.lookup,addr]
    exact left.trans right.symm

end Discv5.RequestEnd.X86_64
