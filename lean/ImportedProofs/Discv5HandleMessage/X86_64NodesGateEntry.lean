import ImportedProofs.Discv5HandleMessage.X86_64NodesHost
import ImportedProofs.Discv5HandleMessage.Allocation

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
open Bucket.X86_64 (read_write_word)
open OnAddNode.X86_64 (reader)
open EthLib.Serialization.Rlp (Item)
open LookupAdvance (lookupArea)
open OnPong (Compatible privateByte)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage (FrameAt Directory Stored pingInput pongInput findInput nodesInput ReplyRoom)
open MsgFinish (nativeBytes)

variable {l : Layout} {d : SendMessage.Input} {code : Address → Prop} {initial : Cpu}
  {m : Arm64.Memory} {body id : ByteArray} {xs : List EthLib.Serialization.Rlp.Item}
  {b : Directory} {sp : Word}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l (nodesInput l m d b id xs) d code initial}

structure SaveMap (s : Cpu) : Prop where
  ownImage : ImageLoaded s.rip s.mem
  codeValid : (callerCode s).Valid
  returnOutside : ¬(callerCode s).Contains (continuation s)

theorem from_dispatch (arch : l.isa = .x86_64) (allocation : FrameAt (own l) sp)
    (mapping : SaveMap initial)
    (live : initial.ms = none)
    (atSP : initial.regs.rsp = sp - 8#64) (direction : initial.flags.df = false)
    (work : initial.regs.rdi = l.scratch.base)
    (data : HandleMessage.Supplied l m (byteView initial.mem) d b id xs .nodes)
    {r : OnAddNode.Reader} (views : Views r m)
    (needs : HandleMessage.Needs l m d b id xs .nodes)
    (held : HandleMessage.Retained l m (byteView initial.mem))
    (usable : Selected (nodesInput l m d b id xs) → UsableLookup (activeRow r l (nodesInput l m d b id xs)))
    (host : MessageHost auth c) :
    Boundary auth c := by
  have bytes : (own l).bytes = 72 + 8 := by
    change (match l.isa with | .arm64 => 96 | .x86_64 => 80 | .riscv64 => 112) = _
    rw [arch]
  obtain ⟨low,baseEq,inside⟩ := allocation.save (u := initial.regs.rsp) 72 8 bytes
    atSP
  have position : (stack initial).base = top l := by
    exact baseEq
  have apart : (stack initial).Disjoint (callerCode initial) := by
    intro q onStack onCode
    exact host.envelope.separate q (host.image q onCode) (inside q onStack)
  have entry : SaveEntry initial := {
    running := live
    ownImage := mapping.ownImage
    codeValid := mapping.codeValid
    stackLower := low
    stackSeparate := apart
    returnOutside := mapping.returnOutside }
  obtain ⟨before,sources⟩ := data
  have origin : Start l (nodesInput l m d b id xs) d code initial := {
    entry := entry
    arch := arch
    sp := position
    work := work
    image := host.image
    envelope := host.envelope
    retire := host.retire
    before := before
    direction := direction
    child := host.child
    valid := host.valid
    back := host.back }
  apply message_entry host origin
  intro sel
  refine ⟨sources,?_⟩
  rw [HandleMessage.active_preserved views (record_views initial) before.valid needs held]
  exact usable sel

end Discv5.OnNodes.X86_64
