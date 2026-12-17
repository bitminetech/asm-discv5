import ImportedProofs.Discv5OnNodes.RISCV64Bounds
noncomputable section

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

structure MatchArgs (l : Layout) (i : Input) (s : Machine) : Prop where
  first : s.regs.get? .x10 = some l.scratch.base
  second : s.regs.get? .x11 = some (l.scratch.base+176#64)
  id : s.regs.get? .x12 = some (identifier i)
  kind : s.regs.get? .x13 = some 3#64

variable {u : Machine}

theorem MatchArgs.nodeId (h : MatchArgs l i u) :
    RequestMatch.RISCV64.nodeId u = (l.scratch.base+176#64) := by
  rw [RequestMatch.RISCV64.nodeId,h.second]; rfl

theorem MatchArgs.context (h : MatchArgs l i u) :
    RequestMatch.RISCV64.context u = l.scratch.base+8 := by
  rw [RequestMatch.RISCV64.context,RequestMatch.RISCV64.scratch,h.first]; rfl

theorem MatchArgs.root (h : MatchArgs l i u)
    (data : Supplied l i d (ramView p u)) :
    RequestMatch.RISCV64.statePointer p u = l.state := by
  rw [RequestMatch.RISCV64.statePointer,← view_word,h.context]
  exact data.data.state

theorem MatchArgs.table (h : MatchArgs l i u)
    (data : Supplied l i d (ramView p u)) :
    RequestMatch.RISCV64.table p u = l.state+233136 := by
  rw [RequestMatch.RISCV64.table,h.root data]
  rfl

theorem MatchArgs.endpoint (h : MatchArgs l i u) :
    RequestMatch.RISCV64.endpoint u = l.scratch.base+32 := by
  rw [RequestMatch.RISCV64.endpoint,RequestMatch.RISCV64.scratch,h.first]; rfl

theorem MatchArgs.result (h : MatchArgs l i u) (data : Supplied l i d (ramView p u)) :
    RequestMatch.reference (RequestMatch.RISCV64.slotData p u) (RequestMatch.RISCV64.query p u) = matched i := by
  apply matched_eq
  · intro k small
    have loc : RequestMatch.RISCV64.slotAddress (RequestMatch.RISCV64.table p u) k = (record l k).base := by
      rw [RequestMatch.RISCV64.slotAddress,h.table data]
      exact offset_record l k
    unfold RequestMatch.RISCV64.slotData
    rw [loc]
    simp only [← view_word]
    exact data.routing.slots k small
  · unfold RequestMatch.RISCV64.query
    rw [h.nodeId,h.endpoint,h.kind,h.id]
    exact ⟨rfl,rfl,data.sender,data.source⟩

end Discv5.OnNodes.RISCV64
