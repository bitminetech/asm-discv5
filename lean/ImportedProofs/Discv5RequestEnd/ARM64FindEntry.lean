import ImportedProofs.Discv5RequestEnd.ARM64Host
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

theorem find_entry {u : State} {r : Fin 32} (o : Start l i book d code initial)
    (call : Handoff l code s u (childPC initial.pc .node_find) (sitePC initial.pc 17))
    (arg : FindArgs l initial u)
    (data : Released l i book d code r u.mem)
    (host : NodeFind.ARM64.RequestEndHost code u) :
    NodeFind.ARM64.Entry u := by
  have v := o.space.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have idArea : SendMessage.Within (⟨NodeFind.ARM64.needle u,32⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.needle o]
    exact data.layout.id_area v
  have needle (q : Address) (hit : (NodeFind.ARM64.needleLoan u).Contains q) : Reply.Data l q :=
    .inl (idArea.2 q hit)
  have work : u.readReg64 .x0 = l.scratch.base := arg.first
  have context (q : Address) (hit : (NodeFind.ARM64.contextLoan u).Contains q) : Reply.Data l q := by
    rw [NodeFind.ARM64.contextLoan,arg.context] at hit
    exact .inr (.inl ((LookupStart.work_inside o.space).2 q hit))
  have table (q : Address) (hit : (NodeFind.ARM64.tableLoan u).Contains q) : Reply.Data l q := by
    rw [NodeFind.ARM64.tableLoan,arg.table data] at hit
    exact .inl ((data.layout.nodes_area v).2 q hit)
  have apart (q : Address) (hit : (NodeFind.ARM64.stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
    have sep := (call.find_stack o hit).separate o.envelope o.space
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
    contextValid := by rw [work]; exact context_valid v
    needleValid := idArea.1
    tableValid := by rw [arg.root data]; exact (nodes_valid v).1
    tableNonzero := by rw [arg.table data,data.layout.nodes]; exact (nodes_valid v).2
    contextRead := host.contextRead
    needleRead := host.needleRead
    markerRead := host.markerRead
    identifierRead := host.identifierRead
    stackCaller := fun q hit stack => apart q stack (.inl (host.text q (.inl hit)))
    stackCallee := fun q hit stack => apart q stack (.inl (host.text q (.inr hit)))
    stackContext := fun q hit stack => apart q stack (.inr (context q hit))
    stackNeedle := fun q hit stack => apart q stack (.inr (needle q hit))
    stackTable := fun q hit stack => apart q stack (.inr (table q hit))
    returnOutside := host.returnOutside
    returnAligned := by rw [show NodeFind.ARM64.returnPC u = (sitePC initial.pc 17) from call.back]; exact (o.entry.callerImage 17).1
    returnExecutable := host.returnExecutable }

end Discv5.RequestEnd.ARM64
