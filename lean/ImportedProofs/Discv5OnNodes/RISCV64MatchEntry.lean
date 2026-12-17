import ImportedProofs.Discv5OnNodes.RISCV64MatchArgs
noncomputable section

namespace Discv5.RequestMatch.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine Site Encoding pointer rightPointer link)
open Discv5.Bucket.RISCV64 (Placement view OrdinaryWordWrite savedGpr)

structure NodesHost (code : Address → Prop) (placement : Placement) (s : Machine) (base : Address) : Prop where
  alignment : base.toNat % 4 = 0
  callerValid : (callerCode base).Valid
  calleeValid : (calleeCode base).Valid
  calleeBelow : 6576 ≤ base.toNat
  callerLoaded : Loaded placement s base
  calleeLoaded : Discv5.Model.ByteEqual.RISCV64.ImageMapped (view placement s) (target base)
  codeApart : (calleeCode base).Disjoint (callerCode base)
  linkAligned : (link s).toNat % 2 = 0
  linkExecutable : placement.executable (link s)
  platform : Boundary placement s base
  text : ∀ q, InputCode base q → code q
  outside : ¬ InputCode base (link s)
  resume : ∀ i < 4, code (link s + BitVec.ofNat 64 i)

end Discv5.RequestMatch.RISCV64

namespace Discv5.OnNodes.RISCV64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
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

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {n j : Nat} {q : Address}

open RequestEnd (context_valid)

theorem match_entry {u : Machine} (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .request_match) (sitePC base 41))
    (arg : MatchArgs l i u)
    (data : Supplied l i d (ramView p u))
    (host : RequestMatch.RISCV64.NodesHost code p u (childPC base .request_match)) :
    RequestMatch.RISCV64.Entry p u (childPC base .request_match) := by
  have v := o.retire.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have size : l.state.toNat + 245392 ≤ 2^64 := v.state.1
  have head : l.scratch.base.toNat + 64 ≤ 2^64 := by have := scratch_size v; omega
  have idArea : SendMessage.Within (⟨RequestMatch.RISCV64.nodeId u,32⟩ : Crypto.Baseline.Region) l.scratch := by
    rw [arg.nodeId]
    exact SendMessage.offset_within v.scratch.1 (off := 176) (by have := v.room; omega) (by decide)
  have needle (q : Address) (hit : (RequestMatch.RISCV64.idLoan u).Contains q) : Reply.Data l q :=
    .inr (.inl (idArea.2 q hit))
  have ep (q : Address) (hit : (RequestMatch.RISCV64.endpointLoan u).Contains q) : Reply.Data l q := by
    rw [RequestMatch.RISCV64.endpointLoan,arg.endpoint] at hit
    exact .inr (.inl ((o.retire.scratch_inside (by decide : 32+32 ≤ 65536) (by decide)).2 _ hit))
  have work : RequestMatch.RISCV64.scratch u = l.scratch.base := by rw [RequestMatch.RISCV64.scratch,arg.first]; rfl
  have context (q : Address) (hit : (RequestMatch.RISCV64.contextLoan u).Contains q) : Reply.Data l q := by
    rw [RequestMatch.RISCV64.contextLoan,arg.context] at hit
    exact .inr (.inl ((LookupStart.work_inside o.retire).2 q hit))
  have table (q : Address) (hit : (RequestMatch.RISCV64.tableLoan p u).Contains q) : Reply.Data l q := by
    rw [RequestMatch.RISCV64.tableLoan,arg.table data] at hit
    exact .inl ((table_inside v).2 q hit)
  have apart (q : Address) (hit : (RequestMatch.RISCV64.stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
    have sep := (call.find_stack o hit).separate o.envelope o.retire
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
    stackReg := by rw [RequestMatch.RISCV64.stackPointer,call.sp]; rfl
    stackAligned := aligned
    stackLower := by change 112 ≤ (stackPointer u).toNat; omega
    stackApart := by
      intro q stack
      have exclude := apart q stack
      refine ⟨fun text => exclude (.inl (host.text q text)),?_⟩
      rintro (ctx|tab|id|source)
      · exact exclude (.inr (context q ctx))
      · exact exclude (.inr (table q tab))
      · exact exclude (.inr (needle q id))
      · exact exclude (.inr (ep q source))
    contextReg := by rw [RequestMatch.RISCV64.scratch,arg.first]; rfl
    rightReg := by rw [RequestMatch.RISCV64.nodeId,arg.second]; rfl
    contextValid := by rw [work]; exact context_valid v
    tableValid := by rw [arg.root data]; change l.state.toNat + 233136 + 4864 ≤ 2^64; omega
    idValid := idArea.1
    endpointValid := by rw [work]; exact head
    typeReg := by rw [RequestMatch.RISCV64.query,arg.kind]; rfl
    nonceReg := by rw [RequestMatch.RISCV64.query,arg.id]; rfl
    tableAligned := by
      rw [arg.table data]
      exact (SendMessage.offset_aligned (off := 233136) (n := 4864)
        v.state (by change 233136+4864 ≤ 245392; decide) (by decide) (by decide)).2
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

end Discv5.OnNodes.RISCV64
