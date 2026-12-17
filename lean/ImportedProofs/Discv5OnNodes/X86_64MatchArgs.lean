import ImportedProofs.Discv5OnNodes.X86_64Bounds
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

structure MatchArgs (l : Layout) (i : Input) (s : Cpu) : Prop where
  first : s.regs.rdi = l.scratch.base
  second : s.regs.rsi = (l.scratch.base+176#64)
  id : s.regs.rdx = identifier i
  kind : s.regs.rcx = 3#64

variable {u : Cpu}

theorem MatchArgs.nodeId (h : MatchArgs l i u) :
    RequestMatch.X86_64.nodeId u = (l.scratch.base+176#64) := by
  exact h.second

theorem MatchArgs.context (h : MatchArgs l i u) :
    RequestMatch.X86_64.context u = l.scratch.base+8 := by
  exact congrArg (· + 8#64) h.first

theorem MatchArgs.root (h : MatchArgs l i u)
    (data : Supplied l i d (byteView u.mem)) :
    u.mem.readSize .q (RequestMatch.X86_64.context u) = l.state := by
  rw [byteView_read64,h.context]
  exact data.data.state

theorem MatchArgs.table (h : MatchArgs l i u)
    (data : Supplied l i d (byteView u.mem)) :
    RequestMatch.X86_64.table u = l.state+233136 := by
  rw [RequestMatch.X86_64.table,h.root data]
  rfl

theorem MatchArgs.endpoint (h : MatchArgs l i u) :
    RequestMatch.X86_64.endpoint u = l.scratch.base+32 := by
  exact congrArg (· + 32#64) h.first

theorem MatchArgs.result (h : MatchArgs l i u) (data : Supplied l i d (byteView u.mem)) :
    RequestMatch.reference (RequestMatch.X86_64.slotData u) (RequestMatch.X86_64.query u) = matched i := by
  apply matched_eq
  · intro k small
    have loc : RequestMatch.X86_64.slotAddress (RequestMatch.X86_64.table u) k = (record l k).base := by
      rw [RequestMatch.X86_64.slotAddress,h.table data]
      exact offset_record l k
    unfold RequestMatch.X86_64.slotData
    rw [loc]
    simp only [byteView_read64]
    exact data.routing.slots k small
  · unfold RequestMatch.X86_64.query
    rw [h.nodeId,h.endpoint]
    exact ⟨h.kind,h.id,data.sender,data.source⟩

end Discv5.OnNodes.X86_64
