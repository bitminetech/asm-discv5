import ImportedProofs.Discv5OnMessagePacket.Borrow
import ImportedProofs.Discv5OnMessagePacket.ARM64Launch
import ImportedProofs.Discv5HandleMessage.ARM64Foundation

namespace Discv5.HandleMessage.ARM64
open Arm64 Discv5.Baseline
open Discv5.Bucket.ARM64 (Access continuation add_imm)
open Discv5.Action.ARM64 (move_gpr)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : State}


open Discv5.Bucket.ARM64 (stack)
open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.ARM64 (fixedRegs)
open Discv5.Bucket.ARM64 (pushed)
variable {code : Word → Prop} {t : State}

open OnMessagePacket (borrowed_stack borrowed_data dispatch_base stack_slice)
open OnMessagePacket.ARM64 (Arguments actual)

structure PacketHost (l : Layout) (code : Word → Prop)
    (initial : State) : Prop where
  callerImage : ImageLoaded initial.pc initial.mem
  callerCodeValid : (callerCode initial).Valid
  stackWrite : initial.mem.canWrite (stack initial).base 96 = true
  continuationSeparate : ¬(callerCode initial).Contains (continuation initial)
  grants : LocalGrants l initial
  free : ∀ q, code q → ¬l.scratch.Contains q
  saved : ∀ q, (stack initial).Contains q → code q
  image : ∀ q, (callerCode initial).Contains q → code q
  awayText : ∀ q, (callerCode initial).Contains q → ¬l.stack.Contains q

theorem packet_origin {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .arm64)
    (input : Incoming l initial.mem plaintext 24)
    (args : Arguments l.scratch.base slot initial .dispatch)
    (live : initial.status = .Running)
    (ptr : initial.sp = l.sp - 96#64) (aligned : initial.sp.toNat % 16 = 0)
    (host : PacketHost l code initial) :
    Origin l code d initial plaintext 24 := by
  simp only [Arguments,actual,OnMessagePacket.Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true] at args
  obtain ⟨enough,frame⟩ := stack_slice valid initial.sp 96 96 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have save : SaveEntry initial :=
    ⟨live,
     host.callerImage,
     host.callerCodeValid,
     enough,
     aligned,
     host.stackWrite,
     fun q st text => host.awayText q text (frame.2 _ st),
     host.continuationSeparate⟩

  exact ⟨save,
    args,
    valid,
    input,
    host.grants,
    fun q h st => borrowed_stack valid h (frame.2 _ st),
    host.free,
    host.saved,
    host.image,
    dispatch_base _ 96 enough aligned (by decide)⟩

end Discv5.HandleMessage.ARM64
