import ImportedProofs.Discv5OnMessagePacket.Borrow
import ImportedProofs.Discv5OnMessagePacket.X86_64Launch
import ImportedProofs.Discv5HandleMessage.X86_64Foundation

namespace Discv5.HandleMessage.X86_64
open X86 Discv5.Baseline
open Discv5.NodeAdd.X86_64 (Access continuation)

set_option maxRecDepth 38000
set_option maxHeartbeats 1500000

open SendMessage (Layout Word)
open Crypto.X86_64 (byteView byteView_read64)

variable {l : Layout} {plaintext body : ByteArray} {offset : Nat} {tag : UInt8}
variable {initial s : Cpu}



open SendMessage (Every Within offset_within)
variable {d : SendMessage.Input}

open PacketEncode.X86_64 (fixedRegs)
variable {auth : MsgFinish.X86_64.Authority}
variable {code : Word → Prop} {t : Cpu}

open OnMessagePacket (borrowed_stack borrowed_data dispatch_base stack_slice)
open OnMessagePacket.X86_64 (Arguments actual)

structure PacketHost (auth : MsgFinish.X86_64.Authority) (l : Layout) (code : Word → Prop)
    (initial : Cpu) : Prop where
  ownImage : ImageLoaded initial.rip initial.mem
  codeValid : (callerCode initial).Valid
  returnOutside : ¬(callerCode initial).Contains (continuation initial)
  grants : LocalGrants auth l initial
  free : ∀ q, code q → ¬l.scratch.Contains q
  saved : ∀ q, (stack initial).Contains q → code q
  image : ∀ q, (callerCode initial).Contains q → code q
  linkCover : ∀ j < 8, code (initial.regs.rsp + BitVec.ofNat 64 j)
  back : canonical (continuation initial) = true
  away : ∀ j < 8, ¬code ((stack initial).base-8#64+BitVec.ofNat 64 j)
  exitPC : canonical (sitePC initial.rip 71) = true
  copyPC : canonical (childPC initial.rip .copy) = true
  fieldPC : canonical (childPC initial.rip .msg_field) = true
  awayText : ∀ q, (callerCode initial).Contains q → ¬l.stack.Contains q

theorem packet_origin {slot : Address}
    (valid : l.Valid d) (arch : l.isa = .x86_64)
    (input : Incoming l (byteView initial.mem) plaintext 24)
    (args : Arguments l.scratch.base slot initial .dispatch)
    (live : initial.ms = none) (forward : initial.flags.df = false)
    (ptr : initial.regs.rsp = l.sp - 64#64) (aligned : initial.regs.rsp.toNat % 16 = 8)
    (host : PacketHost auth l code initial) :
    Origin auth l code d initial plaintext 24 := by
  simp only [Arguments,actual,OnMessagePacket.Port.arguments,List.length_cons,List.length_nil,
    List.take_succ_cons,List.take_zero,List.map_cons,List.map_nil,List.cons.injEq,
    Option.some.injEq,and_true] at args
  obtain ⟨enough,frame⟩ := stack_slice valid initial.regs.rsp 64 56 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have save : SaveEntry initial :=
    ⟨live,
     host.ownImage,
     host.codeValid,
     enough,
     fun q st text => host.awayText q text (frame.2 _ st),
     host.returnOutside⟩
  obtain ⟨more,link⟩ := stack_slice valid initial.regs.rsp 64 64 (by
    simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
      PacketEncode.Frame.depth,arch]) ptr
  have top : initial.regs.rsp.toNat + 8 ≤ 2^64 := by
    have room := valid.stackTop
    have lower := valid.stackRoom
    have fit : 64 ≤ l.depth := by
      simp [Layout.depth,Layout.own,Layout.frame,Layout.linkBytes,PacketEncode.Frame.linkSize,
        PacketEncode.Frame.depth,arch]
    rw [ptr,BitVec.toNat_sub_of_le (by change 64 ≤ l.sp.toNat; omega)]
    change l.sp.toNat - 64 + 8 ≤ 2^64
    omega
  have base : (stack initial).base - 8#64 = initial.regs.rsp - 64#64 := by
    change initial.regs.rsp - 56#64 - 8#64 = _
    rw [BitVec.sub_sub]
    rfl
  have num : ((stack initial).base - 8#64).toNat = initial.regs.rsp.toNat - 64 := by
    rw [base]; exact BitVec.toNat_sub_of_le more
  have slotAlign : ((stack initial).base-8#64).toNat % 16 = 8 := by omega
  have slotValid : (Crypto.Baseline.Region.mk ((stack initial).base-8#64) 8).Valid := by
    change ((stack initial).base-8#64).toNat + 8 ≤ 2^64
    omega
  have privateSlot (j : Nat) (hj : j < 8) :
      ¬Borrowed l ((stack initial).base-8#64+BitVec.ofNat 64 j) := by
    rw [base]
    intro b
    exact borrowed_stack valid b (link.2 _
      (Crypto.ARM64.Imported.caller_region_contains_offset _ link.1 j (by change j < 64; omega)))
  exact ⟨save,
    args,
    valid,
    input,
    host.grants,
    fun q h st => borrowed_stack valid h (frame.2 _ st),
    host.free,
    host.saved,
    host.image,
    host.linkCover,
    top,
    host.back,
    forward,
    slotAlign,
    slotValid,
    host.away,
    privateSlot,
    host.exitPC,
    host.copyPC,
    host.fieldPC⟩

end Discv5.HandleMessage.X86_64
