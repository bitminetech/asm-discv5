import ImportedProofs.Discv5HandleMessage.X86_64FindNodeHost
import ImportedProofs.Discv5HandleMessage.Allocation

namespace Discv5.OnFindNode.X86_64
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open NodesPack (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)
open Discv5.NodeAdd.X86_64 (continuation)
open Discv5.NodeAdd.X86_64 (Access)
open EthLib.Serialization.Rlp (Item)
open Reference.MsgField (subtreeRecords childrenRecords)
open NodesSend (selectorAt)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage (FrameAt Directory Stored pingInput pongInput findInput nodesInput ReplyRoom)
open MsgFinish (nativeBytes)

variable {l : Layout} {d : SendMessage.Input} {code : Address → Prop} {initial : Cpu}
  {m : Arm64.Memory} {body id : ByteArray} {xs : List EthLib.Serialization.Rlp.Item}
  {b : Directory} {sp : Word}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : Driver l (findInput d b id xs) d code initial}

structure SaveMap (s : Cpu) : Prop where
  ownImage : ImageLoaded s.rip s.mem
  codeValid : (callerCode s).Valid
  returnOutside : ¬(callerCode s).Contains (continuation s)

theorem from_dispatch (arch : l.isa = .x86_64) (allocation : FrameAt (own l) sp)
    (mapping : SaveMap initial)
    (live : initial.ms = none)
    (atSP : initial.regs.rsp = sp - 8#64) (direction : initial.flags.df = false)
    (work : initial.regs.rdi = l.scratch.base)
    (data : HandleMessage.Supplied l m (byteView initial.mem) d b id xs .findNode)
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
  have origin : Start l (findInput d b id xs) d code initial := {
    entry := entry
    arch := arch
    sp := position
    work := work
    image := host.image
    envelope := host.envelope
    before := data
    direction := direction
    child := host.child
    valid := host.valid
    back := host.back }
  exact message_entry host origin

end Discv5.OnFindNode.X86_64
