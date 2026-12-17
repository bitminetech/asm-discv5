import ImportedProofs.Discv5RequestEnd.X86_64FindEntry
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

theorem search_entry {u : Cpu} {r : Fin 32} {authn : CandidateFind.X86_64.Authority} (o : Start l i book d code initial)
    (parent : Located l code initial (lookupArea l i.lookup.lookup).base (sitePC initial.rip 47) s)
    (call : Handoff l code s u (childPC initial.rip .candidate_find) (sitePC initial.rip 50))
    (arg : SearchArgs l i.lookup.lookup initial u)
    (data : Released l i book d code r (byteView u.mem))
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (host : CandidateFind.X86_64.RequestEndHost code authn u) :
    CandidateFind.X86_64.Entry authn u := by
  have v := o.space.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have idArea : SendMessage.Within (⟨CandidateFind.X86_64.needle u,32⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.needle o]
    exact data.layout.id_area v
  have needle (q : Address) (hit : (CandidateFind.X86_64.needleLoan u).Contains q) : Reply.Data l q :=
    .inl (idArea.2 q hit)
  have area : SendMessage.Within (⟨CandidateFind.X86_64.lookup u,1848⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.lookup]
    exact lookup_inside v _
  have table (q : Address) (hit : (CandidateFind.X86_64.tableLoan u).Contains q) : Reply.Data l q :=
    .inl (area.2 q hit)
  have apart (q : Address) (hit : (CandidateFind.X86_64.stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
    have sep := (call.search_stack o hit).1.separate o.envelope o.space
    exact fun h => sep (h.imp_left Or.inl)
  exact {
    running := call.live
    callerImage := host.callerImage
    calleeImage := host.calleeImage
    callerCodeValid := host.callerCodeValid
    calleeCodeValid := host.calleeCodeValid
    calleeBelow := host.calleeBelow
    separateCode := host.separateCode
    stackLower := by omega
    stackAligned := aligned
    directionClear := call.direction o parent.toPinned
    returnSlotValid := (call.link o).1
    needleValid := idArea.1
    tableValid := area.1
    countLimit := by rw [arg.count data purpose active]; exact (data.layout.valid purpose active).1
    callerExecutable := host.callerExecutable
    calleeExecutable := host.calleeExecutable
    needleReadable := host.needleReadable
    tableReadable := host.tableReadable
    stackReadable := host.stackReadable
    stackWritable := host.stackWritable
    returnReadable := host.returnReadable
    stackSeparate := by
      intro q stack
      have exclude := apart q stack
      refine ⟨fun text => exclude (.inl (host.text q (.inl text))),
        fun text => exclude (.inl (host.text q (.inr text))),
        fun value => exclude (.inr (needle q value)),fun value => exclude (.inr (table q value)),?_⟩
      intro ret
      exact Nat.not_le.mpr (call.search_stack o stack).2 ret.1
    returnCanonical := by rw [show CandidateFind.X86_64.continuation u = (sitePC initial.rip 50) from call.back]; exact o.valid _
    returnExecutable := host.returnExecutable
    returnSeparate := host.returnSeparate }

end Discv5.RequestEnd.X86_64
