import ImportedProofs.Discv5Reply.X86_64Second

namespace Discv5.SendMessage.X86_64
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

set_option maxRecDepth 26000
set_option maxHeartbeats 1600000

variable {l : Layout} {i : Input} {s : Cpu} {j : Nat} {code : Address → Prop}


open Discv5.NodeAdd.X86_64 (Access)


/-- Placement, grants and scheduler for the second call. Argument values,
    callee stack bounds and the input descriptor are supplied by Reply. -/
structure ReplyHost (v : l.Valid i) (c : Context l i code) (initial : Cpu) : Prop where
  ownImage : ImageLoaded initial.rip initial.mem
  codeValid : (callerCode initial).Valid
  returnOutside : ¬(callerCode initial).Contains (continuation initial)
  image : ∀ q, (callerCode initial).Contains q → code q
  canonical : ∀ child, X86.canonical (childPC initial.rip child) = true
  returns : ∀ n, X86.canonical (sitePC initial.rip n) = true
  prepare : MaterialGrants c initial
  encoder : EncoderGrants c initial
  queue : QueueGrants c initial
  canonicalExit : X86.canonical (continuation initial) = true
  rights : Rights l (callerCode initial).Contains c.bind.auth.readable c.bind.auth.writable c.bind.auth.executable
  address : ∀ a, (scope l code).protected a → X86.canonical a = true
  schedule : ∃ outer : PacketEncode.X86_64.Peer (scope l code),
    c.peer = PacketEncode.X86_64.childPeer outer 0 (encoder_delegation v code 0)

end Discv5.SendMessage.X86_64

namespace Discv5.Reply.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

theorem establish {c : SendMessage.X86_64.Context l i (loan l code)} {dest ret : Address} {n mid : Arm64.Memory}
    (g : Space l i r code) (a : l.isa = .x86_64)
    (basePC : c.base = dest) (stop : c.stop = ret)
    (u : Parameters l dest ret s) (input : Before n l i)
    (kept : Retained l code i n mid (byteView s.mem))
    (m : SendMessage.X86_64.ReplyHost g.valid c s) :
    SendMessage.X86_64.Interface c s := by
  obtain ⟨data,size,offset⟩ := kept.stable.ready g.valid input kept.message
  have top := u.sp
  have room : 72 ≤ l.depth := by rw [Layout.depth_exact,a]; decide
  have low : 72 ≤ s.regs.rsp.toNat := top.symm ▸ room.trans g.valid.stackRoom
  have sep : (SendMessage.X86_64.stack s).Disjoint (SendMessage.X86_64.callerCode s) := by
    intro q hit text
    apply g.separate q (m.image q text)
    apply Or.inl
    apply (g.below room).2
    change (⟨s.regs.rsp - 72#64,72⟩ : Region).Contains q at hit
    rw [top] at hit
    exact hit
  have entry : SendMessage.X86_64.SaveEntry s :=
    ⟨u.live,m.ownImage,m.codeValid,low,sep,m.returnOutside⟩
  have origin : SendMessage.X86_64.Origin c s :=
    ⟨basePC.trans u.pc.symm,stop.trans u.link.symm,entry,g.valid,a,top.symm,g.separate,
      data,u.work,u.peer,u.ep,m.image,u.df,m.canonical,m.returns,input.udp⟩
  exact ⟨⟨origin,m.prepare,m.encoder,m.queue,m.canonicalExit⟩,size,offset,m.rights,m.address,m.schedule⟩

end Discv5.Reply.X86_64
