import ImportedProofs.Discv5HandleMessage.ARM64NodesHost
import ImportedProofs.Discv5HandleMessage.Allocation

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
open OnAddNode.ARM64 (reader)
open EthLib.Serialization.Rlp (Item)
open LookupAdvance (lookupArea)
open OnPong (Compatible privateByte)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage (FrameAt Directory Stored pingInput pongInput findInput nodesInput ReplyRoom)
open MsgFinish (nativeBytes)

variable {l : Layout} {d : SendMessage.Input} {code : Address → Prop} {initial : State}
  {m : Arm64.Memory} {body id : ByteArray} {xs : List EthLib.Serialization.Rlp.Item}
  {b : Directory} {sp : Word}
variable {c : Driver l (nodesInput l m d b id xs) d code initial}

structure SaveMap (s : State) : Prop where
  callerImage : ImageLoaded s.pc s.mem
  callerCodeValid : (callerCode s).Valid
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  continuationSeparate : ¬(callerCode s).Contains (continuation s)

theorem from_dispatch (arch : l.isa = .arm64) (allocation : FrameAt (own l) sp)
    (mapping : SaveMap initial)
    (live : initial.status = .Running)
    (atSP : initial.sp = sp)
    (work : initial.readReg64 (.gpr 0) = l.scratch.base)
    (data : HandleMessage.Supplied l m initial.mem d b id xs .nodes)
    {r : OnAddNode.Reader} (views : Views r m)
    (needs : HandleMessage.Needs l m d b id xs .nodes)
    (held : HandleMessage.Retained l m initial.mem)
    (usable : Selected (nodesInput l m d b id xs) → UsableLookup (activeRow r l (nodesInput l m d b id xs)))
    (host : MessageHost c) :
    Boundary c := by
  have bytes : (own l).bytes = 96 + 0 := by
    change (match l.isa with | .arm64 => 96 | .x86_64 => 80 | .riscv64 => 112) = _
    rw [arch]
  obtain ⟨low,baseEq,inside⟩ := allocation.save (u := initial.sp) 96 0 bytes
    (by rw [atSP]; exact (BitVec.sub_zero sp).symm)
  have position : (stack initial).base = top l := by
    exact baseEq
  have apart : (stack initial).Disjoint (callerCode initial) := by
    intro q onStack onCode
    exact host.envelope.separate q (host.image q onCode) (inside q onStack)
  have entry : SaveEntry initial := {
    running := live
    callerImage := mapping.callerImage
    callerCodeValid := mapping.callerCodeValid
    stackLower := low
    stackAligned := by rw [atSP]; exact allocation.aligned
    stackWrite := mapping.stackWrite
    stackSeparate := apart
    continuationSeparate := mapping.continuationSeparate }
  obtain ⟨before,sources⟩ := data
  have origin : Start l (nodesInput l m d b id xs) d code initial := {
    entry := entry
    arch := arch
    sp := position
    work := work
    image := host.image
    envelope := host.envelope
    retire := host.retire
    before := before }
  apply message_entry host origin
  intro sel
  refine ⟨sources,?_⟩
  rw [HandleMessage.active_preserved views (record_views initial) before.valid needs held]
  exact usable sel

end Discv5.OnNodes.ARM64
