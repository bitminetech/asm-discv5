import ImportedProofs.Discv5Reply.X86_64Host
import ImportedProofs.Discv5RequestDispatch.X86_64Public

namespace Discv5.RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Cpu} {l : Layout} {i : Input} {q : Word}
variable {auth : MsgFinish.X86_64.Authority}

open Reply (loan)
open Discv5.Bucket.X86_64 (stack)

variable {code : Address → Prop}

theorem establish {c : SendMessage.X86_64.Context l i (loan l code)} {dest ret : Address}
    (g : Space l i code) (a : l.isa = .x86_64)
    (basePC : c.base = dest) (stop : c.stop = ret)
    (u : Reply.X86_64.Parameters l dest ret s)
    (data : SendMessage.Inputs (byteView s.mem) l i)
    (size : (byteView s.mem).read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes)
    (offset : (byteView s.mem).read64 (l.actions.base+8) = 24)
    (m : SendMessage.X86_64.ReplyHost g.valid c s) :
    SendMessage.X86_64.Interface c s := by
  have top := u.sp
  have room : 72 ≤ l.depth := by rw [Layout.depth_exact,a]; decide
  have low : 72 ≤ s.regs.rsp.toNat := top.symm ▸ room.trans g.valid.stackRoom
  have sep : (SendMessage.X86_64.stack s).Disjoint (SendMessage.X86_64.callerCode s) := by
    intro q hit text
    apply g.separate q (m.image q text)
    apply Or.inl
    apply (g.stackAt_in (n := 72) room (by omega)).2
    change (⟨s.regs.rsp - 72#64,72⟩ : Region).Contains q at hit
    rw [top] at hit
    exact hit
  have entry : SendMessage.X86_64.SaveEntry s :=
    ⟨u.live,m.ownImage,m.codeValid,low,sep,m.returnOutside⟩
  have origin : SendMessage.X86_64.Origin c s :=
    ⟨basePC.trans u.pc.symm,stop.trans u.link.symm,entry,g.valid,a,top.symm,g.separate,
      data,u.work,u.peer,u.ep,m.image,u.df,m.canonical,m.returns,data.udp⟩
  exact ⟨⟨origin,m.prepare,m.encoder,m.queue,m.canonicalExit⟩,size,offset,m.rights,m.address,m.schedule⟩

end Discv5.RequestDispatch.X86_64
