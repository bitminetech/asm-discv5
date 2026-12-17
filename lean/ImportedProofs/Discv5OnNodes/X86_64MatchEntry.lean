import ImportedProofs.Discv5OnNodes.X86_64MatchArgs
namespace Discv5.RequestMatch.X86_64
open X86 Discv5.Baseline

structure NodesHost (code : Address → Prop) (authority : Authority) (s : Cpu) : Prop where
  callerImage : ImageLoaded s.rip s.mem
  calleeImage : Discv5.Model.ByteEqual.X86_64.ImageLoaded (target s.rip) s.mem
  callerCodeValid : (callerCode s).Valid
  calleeCodeValid : (calleeCode s).Valid
  calleeBelow : 7488 ≤ s.rip.toNat
  separateCode : (calleeCode s).Disjoint (callerCode s)
  callerExecutable : Executable authority.toAuthority (callerCode s)
  calleeExecutable : Executable authority.toAuthority (calleeCode s)
  contextReadable : Readable authority.toAuthority (contextLoan s)
  idReadable : Readable authority.toAuthority (idLoan s)
  endpointReadable : Readable authority.toAuthority (endpointLoan s)
  tableReadable : Readable authority.toAuthority (tableLoan s)
  stackReadable : Readable authority.toAuthority (stack s)
  stackWritable : ∀ addr, (stack s).Contains addr → authority.write addr
  returnReadable : Readable authority.toAuthority (returnSlot s)
  returnExecutable : authority.exec (continuation s)
  returnSeparate : ¬(callerCode s).Contains (continuation s) ∧ ¬(calleeCode s).Contains (continuation s)
  text : ∀ q, (callerCode s).Contains q ∨ (calleeCode s).Contains q → code q

end Discv5.RequestMatch.X86_64

namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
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

open RequestEnd (context_valid)

theorem match_entry {u : Cpu} {authn : RequestMatch.X86_64.Authority} (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .request_match) (sitePC initial.rip 34))
    (arg : MatchArgs l i u)
    (data : Supplied l i d (byteView u.mem))
    (host : RequestMatch.X86_64.NodesHost code authn u) :
    RequestMatch.X86_64.Entry authn u := by
  have v := o.retire.valid
  obtain ⟨low,aligned,_⟩ := call.bounds o
  have size : l.state.toNat + 245392 ≤ 2^64 := v.state.1
  have head : l.scratch.base.toNat + 64 ≤ 2^64 := by have := scratch_size v; omega
  have idArea : SendMessage.Within (⟨RequestMatch.X86_64.nodeId u,32⟩ : Crypto.Baseline.Region) l.scratch := by
    rw [arg.nodeId]
    exact SendMessage.offset_within v.scratch.1 (off := 176) (by have := v.room; omega) (by decide)
  have needle (q : Address) (hit : (RequestMatch.X86_64.idLoan u).Contains q) : Reply.Data l q :=
    .inr (.inl (idArea.2 q hit))
  have ep (q : Address) (hit : (RequestMatch.X86_64.endpointLoan u).Contains q) : Reply.Data l q := by
    rw [RequestMatch.X86_64.endpointLoan,arg.endpoint] at hit
    exact .inr (.inl ((o.retire.scratch_inside (by decide : 32+32 ≤ 65536) (by decide)).2 _ hit))
  have work : u.regs.rdi = l.scratch.base := arg.first
  have context (q : Address) (hit : (RequestMatch.X86_64.contextLoan u).Contains q) : Reply.Data l q := by
    rw [RequestMatch.X86_64.contextLoan,arg.context] at hit
    exact .inr (.inl ((LookupStart.work_inside o.retire).2 q hit))
  have table (q : Address) (hit : (RequestMatch.X86_64.tableLoan u).Contains q) : Reply.Data l q := by
    rw [RequestMatch.X86_64.tableLoan,arg.table data] at hit
    exact .inl ((table_inside v).2 q hit)
  have apart (q : Address) (hit : (RequestMatch.X86_64.stack u).Contains q) : ¬ (code q ∨ Reply.Data l q) := by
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
    idValid := idArea.1
    endpointValid := by rw [work]; exact head
    tableValid := by rw [arg.root data]; change l.state.toNat + 233136 + 4864 ≤ 2^64; omega
    callerExecutable := host.callerExecutable
    calleeExecutable := host.calleeExecutable
    contextReadable := host.contextReadable
    idReadable := host.idReadable
    endpointReadable := host.endpointReadable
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
        fun value => exclude (.inr (needle q value)),fun value => exclude (.inr (ep q value)),fun value => exclude (.inr (table q value)),?_⟩
      intro ret
      exact Nat.not_le.mpr (call.find_stack o stack).2 ret.1
    returnCanonical := by rw [show RequestMatch.X86_64.continuation u = (sitePC initial.rip 34) from call.back]; exact o.valid _
    returnExecutable := host.returnExecutable
    returnSeparate := host.returnSeparate }

end Discv5.OnNodes.X86_64
