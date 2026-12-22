import ImportedProofs.Secp256k1Sign.DatagramPairedX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Discv5.Copy.X86_64 (Grants Completed Entry Observation)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_outside frame_saved_memory store64_outside)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxHeartbeats 6200000
set_option maxRecDepth 54000
attribute [local irreducible] execute Mem.readSize Mem.writeSize normalized

variable {l : LinkLayout} {b : Buffers} {i : Input} {s t u : Cpu}
  {xs ys : List Observation} {f g : Grants}


structure AtSite (base stack : Word) (part : Block) (s : Cpu) : Prop where
  pc : s.rip = base + BitVec.ofNat 64 (offset part)
  top : s.regs.rsp = stack
  live : s.ms = none

structure FrontFields (base stack : Word) (b : Buffers) (i : Input) (s t u : Cpu) : Prop where
  enter : AtSite base stack .entry s
  first : AtSite base (stack-56) (.call .copyEndpoint) (execute prepare s)
  test : AtSite base (stack-56) .family t
  family : familyWord t = i.sender.family
  read : t.regs.r15 = b.scratch
  clear : familyWord t = 4#64 → AtSite base (stack-56) .clear (execute familyTest t)
  zero : (execute familyTest t).regs.r15 = b.scratch
  stage : AtSite base (stack-56) .packet (normalized t)
  ctx : (normalized t).regs.r15 = b.scratch
  event : (normalized t).regs.rbx = b.event
  second : AtSite base (stack-56) (.call .copyPacket) (execute packetArgs (normalized t))
  decode : AtSite base (stack-56) .decode u
  scratch : u.regs.r15 = b.scratch
  last : AtSite base (stack-56) (.call .packetDecode) (execute decodeArgs u)

theorem CopiedPacket.fields (p : CopiedPacket l b i f g s t u xs ys) :
    FrontFields s.rip s.regs.rsp b i s t u := by
  have a := p.start
  have o := open_frame s a.live
  have h := a.prepare p.first p.entry
  obtain ⟨_,pc,sp,ok,kept,_⟩ := a.first.result p.first
  change t.rip = s.rip+38 at pc
  change t.regs.rsp = s.regs.rsp-64+8 at sp
  have top : s.regs.rsp-64+8 = s.regs.rsp-56 := by
    rw [BitVec.sub_eq_add_neg,BitVec.add_assoc,BitVec.sub_eq_add_neg]
    rfl
  rw [top] at sp
  obtain ⟨_,_,_,ptr,ev,_⟩ := entry_shape l s a.live a.endpoint
  have ctx : t.regs.r15 = b.scratch :=
    (congrArg (fun q : Cpu => q.regs.r15) kept).trans (ptr.trans a.scratch)
  have event : t.regs.rbx = b.event :=
    (congrArg (fun q : Cpu => q.regs.rbx) kept).trans (ev.trans a.event)
  obtain ⟨atClear,_,running,reg,_⟩ := family_effect t _ pc ok a.branch
  obtain ⟨ip,_,ready,regs,_⟩ := normalize_effect t _ pc ok a.branch
  obtain ⟨call,go,_,stay,_⟩ := packet_effect _ ready
  rw [ip,BitVec.add_assoc] at call
  obtain ⟨_,next,base,valid,scratch,_⟩ := h.copied a p.first p.second
  rw [top] at base
  obtain ⟨last,done,_,_,back,_⟩ := decode_effect u valid
  rw [next,BitVec.add_assoc] at last
  have mid : (normalized t).regs.rsp = s.regs.rsp - 56 := by rw [regs,sp]
  refine ⟨⟨by change _ = _ + 0#64; simp,rfl,a.live⟩,
    ⟨o.pc,o.stack,o.live⟩,⟨pc,sp,ok⟩,h.family,ctx,?_,by rw [reg,ctx],
    ⟨ip,mid,ready⟩,by rw [regs,ctx],by rw [regs,event],
    ⟨call,stay.trans mid,go⟩,⟨next,base,valid⟩,scratch,⟨last,back.trans base,done⟩⟩
  intro four
  rw [if_pos four] at atClear
  exact ⟨atClear,by rw [reg,sp],running⟩

end Discv5.OnDatagram.X86_64
