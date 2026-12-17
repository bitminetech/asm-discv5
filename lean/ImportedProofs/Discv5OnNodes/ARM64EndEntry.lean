import ImportedProofs.Discv5OnNodes.ARM64ChildStack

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

open OnAddNode.ARM64 (reader)
variable {u : State}
variable {c : RequestEnd.ARM64.Driver l (closing l i d (reader s) s.mem) (directory l (closing l i d (reader s) s.mem) d s.mem) (queued l d s.mem) (borrow l code) u} {amount : Nat}

theorem end_entry (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.pc .request_end) (sitePC initial.pc 107))
    (arg : EndArgs l (indexOf i) u)
    (h : Pending l i (withUsed d amount) code (reader s) s.mem)
    (host : RequestEnd.ARM64.PongHost c) :
    RequestEnd.ARM64.Boundary c := by
  apply host.boundary
  obtain ⟨low,alignment,_⟩ := call.bounds o
  have apart : (stack u).Disjoint (RequestEnd.ARM64.callerCode u) := by
    intro q memberQ hit
    exact o.envelope.child.separate q (host.image q hit) (call.outer_inside o memberQ)
  have ready : RequestEnd.ARM64.SaveEntry u := {
    running := call.live
    callerImage := host.callerImage
    callerCodeValid := host.callerCodeValid
    stackLower := by omega
    stackAligned := alignment
    stackWrite := host.stackWrite
    stackSeparate := apart
    continuationSeparate := host.continuationSeparate }
  have req : (closing l i d (reader s) s.mem).request = (record l (indexOf i)).base := by
    change (record l (closingSlot i).val).base = _
    rw [closing_index h.selected]
  exact {
    entry := ready
    arch := o.arch
    sp := call.outer_base o
    work := arg.first
    image := host.image
    envelope := o.envelope.child
    req := arg.second.trans req.symm
    ok := arg.third
    before := h.close call.setup.same }

theorem end_post {ys}
    (call : Handoff l code initial s u (childPC initial.pc .request_end) (sitePC initial.pc 107))
    (env : RequestEnd.ARM64.Boundary c)
    (run : RequestEnd.ARM64.Execution c ys t) :
    Pinned l code initial (sitePC initial.pc 107) t ∧
    RequestEnd.Outcome l (directory l (closing l i d (reader s) s.mem) d s.mem) (queued l d s.mem) (borrow l code)
      u.mem t.mem (RequestEnd.reference (closing l i d (reader s) s.mem)) ∧
    RequestEnd.ARM64.Settlement c ys t := by
  have checked := ARM64.discv5_request_end.equal
  have result := checked.reference _ _ _ _ _ _ c env ys t run
  have ret := checked.abi _ _ _ _ _ _ c env ys t run
  have save := (checked.concurrency _ _ _ _ _ _ c env ys t run).text
  exact ⟨call.resume ret save,result⟩

end Discv5.OnNodes.ARM64
