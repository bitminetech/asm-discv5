import ImportedProofs.Discv5RequestEnd.X86_64Host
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

theorem find_entry {u : Cpu} {r : Fin 32} {authn : NodeFind.X86_64.Authority} (o : Start l i book d code initial)
    (parent : Pinned l code initial (sitePC initial.rip 14) s)
    (call : Handoff l code s u (childPC initial.rip .node_find) (sitePC initial.rip 17))
    (arg : FindArgs l initial u)
    (data : Released l i book d code r (byteView u.mem))
    (host : NodeFind.X86_64.RequestEndHost code authn u) :
    NodeFind.X86_64.Entry authn u := by
  have v := o.space.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have idArea : SendMessage.Within (⟨NodeFind.X86_64.needle u,32⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.needle o]
    exact data.layout.id_area v
  have needle (q : Address) (hit : (NodeFind.X86_64.needleLoan u).Contains q) : Reply.Data l q :=
    .inl (idArea.2 q hit)
  have work : u.regs.rdi = l.scratch.base := arg.first
  have context (q : Address) (hit : (NodeFind.X86_64.contextLoan u).Contains q) : Reply.Data l q := by
    rw [NodeFind.X86_64.contextLoan,arg.context] at hit
    exact .inr (.inl ((LookupStart.work_inside o.space).2 q hit))
  have table (q : Address) (hit : (NodeFind.X86_64.tableLoan u).Contains q) : Reply.Data l q := by
    rw [NodeFind.X86_64.tableLoan,arg.table data] at hit
    exact .inl ((data.layout.nodes_area v).2 q hit)
  have apart (q : Address) (hit : (NodeFind.X86_64.stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
    have sep := (call.find_stack o hit).1.separate o.envelope o.space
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
    directionClear := call.direction o parent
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
    returnCanonical := by rw [show NodeFind.X86_64.continuation u = (sitePC initial.rip 17) from call.back]; exact o.valid _
    returnExecutable := host.returnExecutable
    returnSeparate := host.returnSeparate }

end Discv5.RequestEnd.X86_64
