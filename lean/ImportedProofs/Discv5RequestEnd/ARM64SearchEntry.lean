import ImportedProofs.Discv5RequestEnd.ARM64FindEntry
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

theorem search_entry {u : State} {r : Fin 32} (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.pc .candidate_find) (sitePC initial.pc 55))
    (arg : SearchArgs l i.lookup.lookup initial u)
    (data : Released l i book d code r u.mem)
    (purpose : i.purpose = 1) (active : i.lookup.active ≠ 0)
    (host : CandidateFind.ARM64.RequestEndHost code u) :
    CandidateFind.ARM64.Entry u := by
  have v := o.space.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have idArea : SendMessage.Within (⟨CandidateFind.ARM64.needle u,32⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.needle o]
    exact data.layout.id_area v
  have needle (q : Address) (hit : (CandidateFind.ARM64.needleLoan u).Contains q) : Reply.Data l q :=
    .inl (idArea.2 q hit)
  have area : SendMessage.Within (⟨CandidateFind.ARM64.lookup u,1848⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.lookup]
    exact lookup_inside v _
  have table (q : Address) (hit : (CandidateFind.ARM64.tableLoan u).Contains q) : Reply.Data l q :=
    .inl (area.2 q hit)
  have apart (q : Address) (hit : (CandidateFind.ARM64.stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
    have sep := (call.search_stack o hit).separate o.envelope o.space
    exact fun h => sep (h.imp_left Or.inl)
  exact {
    running := call.live
    callerImage := host.callerImage
    calleeImage := host.calleeImage
    callerValid := host.callerValid
    calleeValid := host.calleeValid
    calleeBelow := host.calleeBelow
    separateCode := host.separateCode
    stackLower := by omega
    stackAligned := aligned
    stackRead := host.stackRead
    stackWrite := host.stackWrite
    needleValid := idArea.1
    tableValid := area.1
    countLimit := by rw [arg.count data purpose active]; exact (data.layout.valid purpose active).1
    countRead := host.countRead
    needleRead := host.needleRead
    candidateRead := host.candidateRead
    stackCaller := fun q hit stack => apart q stack (.inl (host.text q (.inl hit)))
    stackCallee := fun q hit stack => apart q stack (.inl (host.text q (.inr hit)))
    stackNeedle := fun q hit stack => apart q stack (.inr (needle q hit))
    stackTable := fun q hit stack => apart q stack (.inr (table q hit))
    returnOutside := host.returnOutside
    returnAligned := by rw [show CandidateFind.ARM64.returnPC u = (sitePC initial.pc 55) from call.back]; exact (o.entry.callerImage 55).1
    returnExecutable := host.returnExecutable }

end Discv5.RequestEnd.ARM64
