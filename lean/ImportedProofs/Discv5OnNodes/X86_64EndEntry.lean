import ImportedProofs.Discv5OnNodes.X86_64ChildStack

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

open Bucket.X86_64 (read_write_word)

open OnAddNode.X86_64 (reader)
variable {u : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {c : RequestEnd.X86_64.Driver l (closing l i d (reader s) (byteView s.mem)) (directory l (closing l i d (reader s) (byteView s.mem)) d (byteView s.mem)) (queued l d (byteView s.mem)) (borrow l code) u} {amount : Nat}

theorem end_entry (o : Start l i d code initial)
    (call : Handoff l code initial s u (childPC initial.rip .request_end) (sitePC initial.rip 91))
    (arg : EndArgs l (indexOf i) u)
    (h : Pending l i (withUsed d amount) code (reader s) (byteView s.mem))
    (host : RequestEnd.X86_64.PongHost auth c) :
    RequestEnd.X86_64.Boundary auth c := by
  apply host.boundary
  obtain ⟨low,_,_⟩ := call.bounds o
  have apart : (RequestEnd.X86_64.stack u).Disjoint (RequestEnd.X86_64.callerCode u) := by
    intro q memberQ hit
    exact o.envelope.child.separate q (host.image q hit) (call.outer_inside o memberQ)
  have ready : RequestEnd.X86_64.SaveEntry u := {
    running := call.live
    ownImage := host.ownImage
    codeValid := host.codeValid
    stackLower := by omega
    stackSeparate := apart
    returnOutside := host.returnOutside }
  have req : (closing l i d (reader s) (byteView s.mem)).request = (record l (indexOf i)).base := by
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
    before := h.close call.setup.same
    direction := call.direction
    child := host.child
    valid := host.valid
    back := host.back }

theorem end_post {ys}
    (call : Handoff l code initial s u (childPC initial.rip .request_end) (sitePC initial.rip 91))
    (env : RequestEnd.X86_64.Boundary auth c)
    (run : RequestEnd.X86_64.Execution c ys t) :
    Pinned l code initial (sitePC initial.rip 91) t ∧
    RequestEnd.Outcome l (directory l (closing l i d (reader s) (byteView s.mem)) d (byteView s.mem)) (queued l d (byteView s.mem)) (borrow l code)
      (byteView u.mem) (byteView t.mem) (RequestEnd.reference (closing l i d (reader s) (byteView s.mem))) ∧
    RequestEnd.X86_64.Settlement auth c ys t := by
  have checked := X86_64.discv5_request_end.equal
  have result := checked.reference _ _ _ _ _ _ auth c env ys t run
  have ret := checked.abi _ _ _ _ _ _ auth c env ys t run
  have save := (checked.concurrency _ _ _ _ _ _ auth c env ys t run).text
  exact ⟨call.resume ret save,result⟩

end Discv5.OnNodes.X86_64
