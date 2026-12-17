import ImportedProofs.Discv5OnNodes.RISCV64ChildStack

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

open OnAddNode.RISCV64 (reader)
variable {u : Machine}
variable {c : RequestEnd.RISCV64.Driver p (childPC base .request_end) l (closing l i d (reader p s) (ramView p s)) (directory l (closing l i d (reader p s) (ramView p s)) d (ramView p s)) (queued l d (ramView p s)) (borrow l code) u} {amount : Nat}

theorem end_entry (o : Start p base l i d code initial)
    (call : Handoff p base l code initial s u (childPC base .request_end) (sitePC base 110))
    (arg : EndArgs l (indexOf i) u)
    (h : Pending l i (withUsed d amount) code (reader p s) (ramView p s))
    (host : RequestEnd.RISCV64.PongHost c) :
    RequestEnd.RISCV64.Boundary c := by
  apply host.boundary
  obtain ⟨low,alignment,_⟩ := call.bounds o
  have apart : ∀ a b, (RequestEnd.RISCV64.callerCode (childPC base .request_end)).Contains a →
      (stack u).Contains b → p.physical a ≠ p.physical b := by
    intro a b ha hb equal
    have kept := host.image a ha
    have area := call.outer_inside o hb
    have z := o.linear.unique a b (o.envelope.held kept).1 (.inl (.inl (.inr area))) equal
    exact o.envelope.child.separate a kept (z.symm ▸ area)
  have ready : RequestEnd.RISCV64.SaveEntry p u (childPC base .request_end) := {
    pc := call.pc
    stackReg := by rw [stackPointer,call.sp]; rfl
    stackLower := by omega
    stackAligned := alignment
    saved := call.live
    callerValid := host.callerValid
    alignment := host.alignment
    outside := host.outside
    callerLoaded := host.callerLoaded
    integerM := host.integerM
    optionalM := host.optionalM
    profile := host.profile
    fetchRam := host.fetchRam
    stackWriteRam := host.stackWriteRam
    normal := host.normal
    contiguous := host.contiguous
    disjoint := apart }
  have req : (closing l i d (reader p s) (ramView p s)).request = (record l (indexOf i)).base := by
    change (record l (closingSlot i).val).base = _
    rw [closing_index h.selected]
  exact {
    entry := ready
    arch := o.arch
    sp := call.outer_base o
    work := arg.first
    image := host.image
    envelope := o.envelope.child
    req := by rw [RequestEnd.RISCV64.source,arg.second]; exact req.symm
    ok := by rw [RequestEnd.RISCV64.statusArg,arg.third]; rfl
    peer := by rw [RequestEnd.RISCV64.source,arg.second]; rfl
    success := by rw [RequestEnd.RISCV64.statusArg,arg.third]; rfl
    before := h.close call.setup.same
    linear := o.linear
    scratchAligned := o.scratchAligned
    aligned := host.aligned
    region := host.region }

theorem end_post {ys}
    (call : Handoff p base l code initial s u (childPC base .request_end) (sitePC base 110))
    (env : RequestEnd.RISCV64.Boundary c)
    (run : RequestEnd.RISCV64.Execution c ys t) :
    Pinned p base l code initial (sitePC base 110) t ∧
    RequestEnd.Outcome l (directory l (closing l i d (reader p s) (ramView p s)) d (ramView p s)) (queued l d (ramView p s)) (borrow l code)
      (ramView p u) (ramView p t) (RequestEnd.reference (closing l i d (reader p s) (ramView p s))) ∧
    RequestEnd.RISCV64.Settlement c ys t := by
  have checked := RISCV64.discv5_request_end.equal
  have result := checked.reference _ _ _ _ _ _ _ _ c env ys t run
  have ret := checked.abi _ _ _ _ _ _ _ _ c env ys t run
  have save := (checked.concurrency _ _ _ _ _ _ _ _ c env ys t run).text
  exact ⟨call.resume ret save,result⟩

end Discv5.OnNodes.RISCV64
