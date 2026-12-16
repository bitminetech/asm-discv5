import ImportedProofs.Discv5Reply.ARM64Second

namespace Discv5.SendMessage.ARM64
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : State} {j : Nat} {code : Address → Prop}


open Discv5.Bucket.ARM64 (pushed stack Access)


/-- Placement, grants and scheduler for the second call. Argument values,
    callee stack bounds and the input descriptor are supplied by Reply. -/
structure ReplyHost (v : l.Valid i) (c : Context l i code) (initial : State) : Prop where
  callerImage : ImageLoaded initial.pc initial.mem
  callerCodeValid : (callerCode initial).Valid
  stackWrite : initial.mem.canWrite (stack initial).base 96 = true
  continuationSeparate : ¬(callerCode initial).Contains (continuation initial)
  read : ∀ q, (stack initial).Contains q → initial.mem.canRead q 1 = true
  context : initial.mem.canRead (l.scratch.base+8) 8 = true
  write : initial.mem.canWrite (l.header.base+32) 8 = true
  image : ∀ q, (callerCode initial).Contains q → code q
  exec : ∀ s, Reach c initial s → ∀ k : Site, s.mem.canExec (sitePC initial.pc k) 4 = true
  prepare : MaterialGrants c initial
  encoder : EncoderGrants c initial
  queue : QueueGrants c initial
  restore : ∀ {s}, Reach c initial s → ∀ q, (stack initial).Contains q → s.mem.canRead q 1 = true
  rights : Rights l (callerCode initial).Contains (fun q => initial.mem.canRead q 1 = true)
    (fun q => initial.mem.canWrite q 1 = true) (fun q => initial.mem.canExec q 1 = true)
  schedule : ∃ outer : PacketEncode.ARM64.Peer (scope l code),
    c.peer = PacketEncode.ARM64.childPeer outer 0 (encoder_delegation v code 0)

end Discv5.SendMessage.ARM64

namespace Discv5.Reply.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

theorem establish {c : SendMessage.ARM64.Context l i (loan l code)} {dest ret : Address} {n mid : Arm64.Memory}
    (g : Space l i r code) (a : l.isa = .arm64)
    (basePC : c.base = dest) (stop : c.stop = ret)
    (u : Parameters l dest ret s) (input : Before n l i)
    (kept : Retained l code i n mid s.mem)
    (m : SendMessage.ARM64.ReplyHost g.valid c s) :
    SendMessage.ARM64.Interface c s := by
  obtain ⟨data,size,offset⟩ := kept.stable.ready g.valid input kept.message
  have top := u.sp
  have room : 96 ≤ l.depth := by rw [Layout.depth_exact,a]; decide
  have low : 96 ≤ s.sp.toNat := top.symm ▸ room.trans g.valid.stackRoom
  have aligned : s.sp.toNat % 16 = 0 := by
    rw [top,g.valid.stackAlign,Layout.linkBytes,a]
    rfl
  have sep : (stack s).Disjoint (SendMessage.ARM64.callerCode s) := by
    intro q hit text
    apply g.separate q (m.image q text)
    apply Or.inl
    apply (g.below room).2
    change (⟨s.sp - 96#64,96⟩ : Region).Contains q at hit
    rw [top] at hit
    exact hit
  have entry : SendMessage.ARM64.SaveEntry s :=
    ⟨u.live,m.callerImage,m.callerCodeValid,low,aligned,m.stackWrite,sep,m.continuationSeparate⟩
  have origin : SendMessage.ARM64.Origin c s :=
    ⟨basePC.trans u.pc.symm,stop.trans u.link.symm,entry,g.valid,a,top.symm,g.separate,
      data,u.work,u.peer,u.ep,m.read,m.context,m.write,m.image,m.exec,input.udp⟩
  exact ⟨⟨origin,m.prepare,m.encoder,m.queue,m.restore⟩,size,offset,m.rights,m.schedule⟩

end Discv5.Reply.ARM64
