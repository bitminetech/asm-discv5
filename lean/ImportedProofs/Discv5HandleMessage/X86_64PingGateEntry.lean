import ImportedProofs.Discv5HandleMessage.X86_64PingHost
import ImportedProofs.Discv5HandleMessage.Allocation

namespace Discv5.OnPing.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)
open Discv5.NodeAdd.X86_64 (Access)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage (FrameAt Directory Stored pingInput pongInput findInput nodesInput ReplyRoom)
open MsgFinish (nativeBytes)

variable {l : Layout} {d : SendMessage.Input} {code : Address → Prop} {initial : Cpu}
  {m : Arm64.Memory} {body id : ByteArray} {xs : List EthLib.Serialization.Rlp.Item}
  {b : Directory} {sp : Word}
variable {auth : MsgFinish.X86_64.Authority}
variable {c : SendMessage.X86_64.Context l d (Reply.loan l (loan l code))}

structure SaveMap (s : Cpu) : Prop where
  ownImage : ImageLoaded s.rip s.mem
  codeValid : (callerCode s).Valid
  returnOutside : ¬(callerCode s).Contains (continuation s)

theorem from_dispatch (arch : l.isa = .x86_64) (allocation : FrameAt (outer l) sp)
    (mapping : SaveMap initial)
    (live : initial.ms = none)
    (atSP : initial.regs.rsp = sp - 8#64) (direction : initial.flags.df = false)
    (work : initial.regs.rdi = l.scratch.base)
    (data : HandleMessage.Supplied l m (byteView initial.mem) d b id xs .ping)
    (stored : HandleMessage.Stored l (byteView initial.mem) body id xs)
    (room : ReplyRoom l d (response (pingInput l m d id)) code)
    (host : MessageHost room.area.valid auth (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) c initial) :
    Entry auth (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) c initial := by
  have bytes : (outer l).bytes = 56 + 8 := by
    change (match l.isa with | .arm64 => 96 | .x86_64 => 64 | .riscv64 => 112) = _
    rw [arch]
  obtain ⟨low,baseEq,inside⟩ := allocation.save (u := initial.regs.rsp) 56 8 bytes
    atSP
  have linkSize : l.linkBytes = 8 := by
    unfold SendMessage.Layout.linkBytes PacketEncode.Frame.linkSize
    rw [arch]; rfl
  have position : (stack initial).base - 8#64 = level l := by
    change (initial.regs.rsp - BitVec.ofNat 64 56) - 8#64 = level l
    rw [baseEq]
    change (level l + BitVec.ofNat 64 l.linkBytes) - 8#64 = level l
    rw [linkSize]
    exact BitVec.add_sub_cancel _ _
  have apart : (stack initial).Disjoint (callerCode initial) := by
    intro q onStack onCode
    exact room.separate q (host.image q onCode) (inside q onStack)
  have entry : SaveEntry initial := {
    running := live
    ownImage := mapping.ownImage
    codeValid := mapping.codeValid
    stackLower := low
    stackSeparate := apart
    returnOutside := mapping.returnOutside }
  obtain ⟨before,src,parsed,incoming⟩ := data
  have origin : Start l d (pingInput l m d id) code initial := {
    exitValid := host.exitValid
    space := HandleMessage.ping_space stored room
    entry := entry
    arch := arch
    sp := position
    work := work
    input := before
    parsed := parsed
    source := src
    image := host.image
    direction := direction
    child := host.child
    back := host.back }
  exact message_entry host origin incoming

end Discv5.OnPing.X86_64
