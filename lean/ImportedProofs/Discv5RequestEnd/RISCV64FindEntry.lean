import ImportedProofs.Discv5RequestEnd.RISCV64Host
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

theorem find_entry {u : Machine} {r : Fin 32} (o : Start p base l i book d code initial)
    (call : Handoff p l code s u (childPC base .node_find) (sitePC base 24))
    (arg : FindArgs l initial u)
    (data : Released l i book d code r (ramView p u))
    (host : NodeFind.RISCV64.RequestEndHost code p u (childPC base .node_find)) :
    NodeFind.RISCV64.Entry p u (childPC base .node_find) := by
  have v := o.space.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have idArea : SendMessage.Within (⟨NodeFind.RISCV64.needle u,32⟩ : Crypto.Baseline.Region) l.stateArea := by
    rw [arg.needle o]
    exact data.layout.id_area v
  have needle (q : Address) (hit : (NodeFind.RISCV64.needleLoan u).Contains q) : Reply.Data l q :=
    .inl (idArea.2 q hit)
  have work : NodeFind.RISCV64.scratch u = l.scratch.base := by rw [NodeFind.RISCV64.scratch,arg.first]; rfl
  have context (q : Address) (hit : (NodeFind.RISCV64.contextLoan u).Contains q) : Reply.Data l q := by
    rw [NodeFind.RISCV64.contextLoan,arg.context] at hit
    exact .inr (.inl ((LookupStart.work_inside o.space).2 q hit))
  have table (q : Address) (hit : (NodeFind.RISCV64.tableLoan p u).Contains q) : Reply.Data l q := by
    rw [NodeFind.RISCV64.tableLoan,arg.table data] at hit
    exact .inl ((data.layout.nodes_area v).2 q hit)
  have apart (q : Address) (hit : (NodeFind.RISCV64.stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
    have sep := (call.find_stack o hit).separate o.envelope o.space
    exact fun h => sep (h.imp_left Or.inl)
  exact {
    pc := call.pc
    alignment := host.alignment
    callerValid := host.callerValid
    calleeValid := host.calleeValid
    calleeBelow := host.calleeBelow
    callerLoaded := host.callerLoaded
    calleeLoaded := host.calleeLoaded
    codeApart := host.codeApart
    stackReg := by rw [NodeFind.RISCV64.stackPointer,call.sp]; rfl
    stackAligned := aligned
    stackLower := by change 112 ≤ (stackPointer u).toNat; omega
    stackApart := by
      intro q stack
      have exclude := apart q stack
      refine ⟨fun text => exclude (.inl (host.text q text)),?_⟩
      rintro (ctx|tab|id)
      · exact exclude (.inr (context q ctx))
      · exact exclude (.inr (table q tab))
      · exact exclude (.inr (needle q id))
    contextReg := by rw [NodeFind.RISCV64.scratch,arg.first]; rfl
    rightReg := by rw [NodeFind.RISCV64.needle,arg.second]; rfl
    contextValid := by rw [work]; exact context_valid v
    tableValid := by rw [arg.root data]; exact (nodes_valid v).1
    needleValid := idArea.1
    contextAligned := by
      rw [arg.context]
      exact (SendMessage.offset_aligned (off := 8) (n := 8)
        v.scratch (by have := v.room; omega) (by decide) (by decide)).2
    linkReg := by
      obtain ⟨value,hv⟩ := call.live 0 (by decide)
      change u.regs.get? .x1 = some value at hv
      rw [link,hv]
      rfl
    linkAligned := host.linkAligned
    linkExecutable := host.linkExecutable
    linkApart := ⟨host.outside,fun z small hit => apart _ hit (.inl (host.resume z small))⟩
    saved := call.live
    platform := host.platform }

end Discv5.RequestEnd.RISCV64
