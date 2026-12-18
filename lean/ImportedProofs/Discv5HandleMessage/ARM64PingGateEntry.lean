import ImportedProofs.Discv5HandleMessage.ARM64PingHost
import ImportedProofs.Discv5HandleMessage.Allocation

namespace Discv5.OnPing.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)
open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)
open SendMessage (Covers Every)

set_option maxRecDepth 38000
set_option maxHeartbeats 1900000

open HandleMessage (FrameAt Directory Stored pingInput pongInput findInput nodesInput ReplyRoom)
open MsgFinish (nativeBytes)

variable {l : Layout} {d : SendMessage.Input} {code : Address → Prop} {initial : State}
  {m : Arm64.Memory} {body id : ByteArray} {xs : List EthLib.Serialization.Rlp.Item}
  {b : Directory} {sp : Word}
variable {c : SendMessage.ARM64.Context l d (Reply.loan l (loan l code))}

structure SaveMap (s : State) : Prop where
  callerImage : ImageLoaded s.pc s.mem
  callerCodeValid : (callerCode s).Valid
  stackWrite : s.mem.canWrite (stack s).base 96 = true
  continuationSeparate : ¬(callerCode s).Contains (continuation s)

theorem from_dispatch (arch : l.isa = .arm64) (allocation : FrameAt (outer l) sp)
    (mapping : SaveMap initial)
    (live : initial.status = .Running)
    (atSP : initial.sp = sp)
    (work : initial.readReg64 .x0 = l.scratch.base)
    (data : HandleMessage.Supplied l m initial.mem d b id xs .ping)
    (stored : HandleMessage.Stored l initial.mem body id xs)
    (room : ReplyRoom l d (response (pingInput l m d id)) code)
    (host : MessageHost room.area.valid (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) c initial) :
    Entry (pingInput l m d id) (⟨24,.bytes id :: xs⟩ : OnPing.Table) c initial := by
  have bytes : (outer l).bytes = 96 + 0 := by
    change (match l.isa with | .arm64 => 96 | .x86_64 => 64 | .riscv64 => 112) = _
    rw [arch]
  obtain ⟨low,baseEq,inside⟩ := allocation.save (u := initial.sp) 96 0 bytes
    (by rw [atSP]; exact (BitVec.sub_zero sp).symm)
  have linkSize : l.linkBytes = 0 := by
    unfold SendMessage.Layout.linkBytes PacketEncode.Frame.linkSize
    rw [arch]; rfl
  have position : (stack initial).base = level l := by
    change (initial.sp - BitVec.ofNat 64 96) = level l
    rw [baseEq]
    change (level l + BitVec.ofNat 64 l.linkBytes) = level l
    rw [linkSize]
    exact BitVec.add_zero _
  have apart : (stack initial).Disjoint (callerCode initial) := by
    intro q onStack onCode
    exact room.separate q (host.image q onCode) (inside q onStack)
  have entry : SaveEntry initial := {
    running := live
    callerImage := mapping.callerImage
    callerCodeValid := mapping.callerCodeValid
    stackLower := low
    stackAligned := by rw [atSP]; exact allocation.aligned
    stackWrite := mapping.stackWrite
    stackSeparate := apart
    continuationSeparate := mapping.continuationSeparate }
  obtain ⟨before,src,parsed,incoming⟩ := data
  have origin : Start l d (pingInput l m d id) code initial := {
    space := HandleMessage.ping_space stored room
    entry := entry
    arch := arch
    sp := position
    work := work
    input := before
    parsed := parsed
    source := src
    image := host.image }
  exact message_entry host origin incoming

end Discv5.OnPing.ARM64
