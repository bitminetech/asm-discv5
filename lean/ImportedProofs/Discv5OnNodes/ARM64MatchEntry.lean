import ImportedProofs.Discv5OnNodes.ARM64MatchArgs
namespace Discv5.RequestMatch.ARM64
open Arm64 Discv5.Baseline

structure NodesHost (code : Address → Prop) (s : State) : Prop where
  callerImage : ImageLoaded s.pc s.mem
  calleeImage : Discv5.Model.ByteEqual.ARM64.ImageLoaded (target s.pc) s.mem
  callerValid : (callerCode s).Valid
  calleeValid : (calleeCode s).Valid
  calleeBelow : 7520 ≤ s.pc.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  stackRead : ∀ i < 96, s.mem.canRead ((stack s).base + BitVec.ofNat 64 i) 1 = true
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  contextRead : s.mem.canRead (context s) 8 = true
  idRead : Discv5.Model.ByteEqual.ARM64.readable s.mem (nodeId s) comparedSize
  endpointRead : Discv5.Model.ByteEqual.ARM64.readable s.mem (endpoint s) comparedSize
  tableRead : ∀ i < slotCount * slotSize, s.mem.canRead (table s + BitVec.ofNat 64 i) 1 = true
  returnOutside : ¬(callerCode s).Contains (returnPC s) ∧ ¬(calleeCode s).Contains (returnPC s)
  returnExecutable : s.mem.canExec (returnPC s) 4 = true
  text : ∀ q, (callerCode s).Contains q ∨ (calleeCode s).Contains q → code q

end Discv5.RequestMatch.ARM64

namespace Discv5.OnNodes.ARM64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open RequestEnd (context_valid)

theorem match_entry {u : State} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .request_match) (sitePC initial.pc 34))
    (arg : MatchArgs l i u)
    (data : Supplied l i d u.mem)
    (host : RequestMatch.ARM64.NodesHost code u) :
    RequestMatch.ARM64.Entry u := by
  have v := o.retire.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have size : l.state.toNat + 245392 ≤ 2^64 := v.state.1
  have head : l.scratch.base.toNat + 64 ≤ 2^64 := by have := scratch_size v; omega
  have idArea : SendMessage.Within (⟨RequestMatch.ARM64.nodeId u,32⟩ : Crypto.Baseline.Region) l.scratch := by
    rw [arg.nodeId]
    exact SendMessage.offset_within v.scratch.1 (off := 176) (by have := v.room; omega) (by decide)
  have needle (q : Address) (hit : (RequestMatch.ARM64.idLoan u).Contains q) : Reply.Data l q :=
    .inr (.inl (idArea.2 q hit))
  have ep (q : Address) (hit : (RequestMatch.ARM64.endpointLoan u).Contains q) : Reply.Data l q := by
    rw [RequestMatch.ARM64.endpointLoan,arg.endpoint] at hit
    exact .inr (.inl ((o.retire.scratch_inside (by decide : 32+32 ≤ 65536) (by decide)).2 _ hit))
  have work : u.readReg64 .x0 = l.scratch.base := arg.first
  have context (q : Address) (hit : (RequestMatch.ARM64.contextLoan u).Contains q) : Reply.Data l q := by
    rw [RequestMatch.ARM64.contextLoan,arg.context] at hit
    exact .inr (.inl ((LookupStart.work_inside o.retire).2 q hit))
  have table (q : Address) (hit : (RequestMatch.ARM64.tableLoan u).Contains q) : Reply.Data l q := by
    rw [RequestMatch.ARM64.tableLoan,arg.table data] at hit
    exact .inl ((table_inside v).2 q hit)
  have apart (q : Address) (hit : (RequestMatch.ARM64.stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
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
    idValid := idArea.1
    endpointValid := by rw [work]; exact head
    tableValid := by rw [arg.root data]; change l.state.toNat + 233136 + 4864 ≤ 2^64; omega
    tableNonzero := by
      rw [arg.table data]
      have h := record_nonzero v (by decide : 0 < 32)
      change l.state+BitVec.ofNat 64 (233136+152*0) ≠ 0 at h
      simpa using h
    contextRead := host.contextRead
    idRead := host.idRead
    endpointRead := host.endpointRead
    tableRead := host.tableRead
    stackCaller := fun q hit stack => apart q stack (.inl (host.text q (.inl hit)))
    stackCallee := fun q hit stack => apart q stack (.inl (host.text q (.inr hit)))
    stackContext := fun q hit stack => apart q stack (.inr (context q hit))
    stackEndpoint := fun q hit stack => apart q stack (.inr (ep q hit))
    stackId := fun q hit stack => apart q stack (.inr (needle q hit))
    stackTable := fun q hit stack => apart q stack (.inr (table q hit))
    returnOutside := host.returnOutside
    returnAligned := by rw [show RequestMatch.ARM64.returnPC u = (sitePC initial.pc 34) from call.back]; exact (o.entry.callerImage 34).1
    returnExecutable := host.returnExecutable }

end Discv5.OnNodes.ARM64
