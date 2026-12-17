import ImportedProofs.Discv5OnPong.ARM64Needle
namespace Discv5.OnPong.ARM64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {n j : Nat} {q : Address}

open RequestEnd (nodes_valid context_valid)

theorem find_entry {u : State} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .node_find) (sitePC initial.pc 81))
    (arg : FindArgs l j u)
    (lt : j < 32)
    (data : Searchable l i j u.mem)
    (host : NodeFind.ARM64.RequestEndHost code u) :
    NodeFind.ARM64.Entry u := by
  have v := o.retire.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have idArea : SendMessage.Within (⟨NodeFind.ARM64.needle u,32⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.needle]
    exact (end_layout l i d lt).id_area v
  have needle (q : Address) (hit : (NodeFind.ARM64.needleLoan u).Contains q) : Reply.Data l q :=
    .inl (idArea.2 q hit)
  have work : u.readReg64 .x0 = l.scratch.base := arg.first
  have context (q : Address) (hit : (NodeFind.ARM64.contextLoan u).Contains q) : Reply.Data l q := by
    rw [NodeFind.ARM64.contextLoan,arg.context] at hit
    exact .inr (.inl ((LookupStart.work_inside o.retire).2 q hit))
  have table (q : Address) (hit : (NodeFind.ARM64.tableLoan u).Contains q) : Reply.Data l q := by
    rw [NodeFind.ARM64.tableLoan,arg.table data] at hit
    exact .inl (((end_layout l i d lt).nodes_area v).2 q hit)
  have apart (q : Address) (hit : (NodeFind.ARM64.stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
    have sep := (call.find_stack o hit).separate o.envelope o.retire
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
    tableNonzero := by rw [arg.table data]; exact (nodes_valid v).2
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
    returnAligned := by rw [show NodeFind.ARM64.returnPC u = (sitePC initial.pc 81) from call.back]; exact (o.entry.callerImage 81).1
    returnExecutable := host.returnExecutable }

end Discv5.OnPong.ARM64
