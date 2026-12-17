import ImportedProofs.Discv5OnNodes.ARM64Bounds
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

structure MatchArgs (l : Layout) (i : Input) (s : State) : Prop where
  first : s.readReg64 (.gpr 0) = l.scratch.base
  second : s.readReg64 (.gpr 1) = (l.scratch.base+176#64)
  id : s.readReg64 .x2 = identifier i
  kind : s.readReg64 .x3 = 3#64

variable {u : State}

theorem MatchArgs.nodeId (h : MatchArgs l i u) :
    RequestMatch.ARM64.nodeId u = (l.scratch.base+176#64) := by
  exact h.second

theorem MatchArgs.context (h : MatchArgs l i u) :
    RequestMatch.ARM64.context u = l.scratch.base+8 := by
  exact congrArg (· + 8#64) h.first

theorem MatchArgs.root (h : MatchArgs l i u)
    (data : Supplied l i d u.mem) :
    u.mem.read64 (RequestMatch.ARM64.context u) = l.state := by
  rw [h.context]
  exact data.data.state

theorem MatchArgs.table (h : MatchArgs l i u)
    (data : Supplied l i d u.mem) :
    RequestMatch.ARM64.table u = l.state+233136 := by
  rw [RequestMatch.ARM64.table,h.root data]
  rfl

theorem MatchArgs.endpoint (h : MatchArgs l i u) :
    RequestMatch.ARM64.endpoint u = l.scratch.base+32 := by
  exact congrArg (· + 32#64) h.first

theorem MatchArgs.result (h : MatchArgs l i u) (data : Supplied l i d u.mem) :
    RequestMatch.reference (RequestMatch.ARM64.slotData u) (RequestMatch.ARM64.query u) = matched i := by
  apply matched_eq
  · intro k small
    have loc : RequestMatch.ARM64.slotAddress (RequestMatch.ARM64.table u) k = (record l k).base := by
      rw [RequestMatch.ARM64.slotAddress,h.table data]
      exact offset_record l k
    unfold RequestMatch.ARM64.slotData
    rw [loc]
    exact data.routing.slots k small
  · unfold RequestMatch.ARM64.query
    rw [h.nodeId,h.endpoint]
    exact ⟨h.kind,h.id,data.sender,data.source⟩

end Discv5.OnNodes.ARM64
