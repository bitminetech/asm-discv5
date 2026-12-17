import ImportedProofs.Discv5OnPong.X86_64Needle
namespace Discv5.OnPong.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

open RequestEnd (nodes_valid context_valid)

theorem find_entry {u : Cpu} {authn : NodeFind.X86_64.Authority} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .node_find) (sitePC initial.rip 83))
    (arg : FindArgs l j u)
    (lt : j < 32)
    (data : Searchable l i j (byteView u.mem))
    (host : NodeFind.X86_64.RequestEndHost code authn u) :
    NodeFind.X86_64.Entry authn u := by
  have v := o.retire.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have idArea : SendMessage.Within (⟨NodeFind.X86_64.needle u,32⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.needle]
    exact (end_layout l i d lt).id_area v
  have needle (q : Address) (hit : (NodeFind.X86_64.needleLoan u).Contains q) : Reply.Data l q :=
    .inl (idArea.2 q hit)
  have work : u.regs.rdi = l.scratch.base := arg.first
  have context (q : Address) (hit : (NodeFind.X86_64.contextLoan u).Contains q) : Reply.Data l q := by
    rw [NodeFind.X86_64.contextLoan,arg.context] at hit
    exact .inr (.inl ((LookupStart.work_inside o.retire).2 q hit))
  have table (q : Address) (hit : (NodeFind.X86_64.tableLoan u).Contains q) : Reply.Data l q := by
    rw [NodeFind.X86_64.tableLoan,arg.table data] at hit
    exact .inl (((end_layout l i d lt).nodes_area v).2 q hit)
  have apart (q : Address) (hit : (NodeFind.X86_64.stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
    have sep := (call.find_stack o hit).1.separate o.envelope o.retire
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
    directionClear := call.direction
    returnSlotValid := (call.link o).1
    contextValid := by rw [work]; exact context_valid v
    needleValid := idArea.1
    tableValid := by rw [arg.root data]; exact (nodes_valid v).1
    callerExecutable := host.callerExecutable
    calleeExecutable := host.calleeExecutable
    contextReadable := host.contextReadable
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
        fun value => exclude (.inr (context q value)),
        fun value => exclude (.inr (needle q value)),fun value => exclude (.inr (table q value)),?_⟩
      intro ret
      exact Nat.not_le.mpr (call.find_stack o stack).2 ret.1
    returnCanonical := by rw [show NodeFind.X86_64.continuation u = (sitePC initial.rip 83) from call.back]; exact o.valid _
    returnExecutable := host.returnExecutable
    returnSeparate := host.returnSeparate }

end Discv5.OnPong.X86_64
