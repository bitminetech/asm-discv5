import ImportedProofs.Discv5Reply.ARM64Host
import ImportedProofs.Discv5RequestDispatch.ARM64Public

namespace Discv5.RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : State} {l : Layout} {i : Input} {q : Word}

open Reply (loan)
open Discv5.Bucket.ARM64 (stack)

variable {code : Address → Prop}

theorem establish {c : SendMessage.ARM64.Context l i (loan l code)} {dest ret : Address}
    (g : Space l i code) (a : l.isa = .arm64)
    (basePC : c.base = dest) (stop : c.stop = ret)
    (u : Reply.ARM64.Parameters l dest ret s)
    (data : SendMessage.Inputs s.mem l i)
    (size : s.mem.read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes)
    (offset : s.mem.read64 (l.actions.base+8) = 24)
    (m : SendMessage.ARM64.ReplyHost g.valid c s) :
    SendMessage.ARM64.Interface c s := by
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
    apply (g.stackAt_in (n := 96) room (by omega)).2
    change (⟨s.sp - 96#64,96⟩ : Region).Contains q at hit
    rw [top] at hit
    exact hit
  have entry : SendMessage.ARM64.SaveEntry s :=
    ⟨u.live,m.callerImage,m.callerCodeValid,low,aligned,m.stackWrite,sep,m.continuationSeparate⟩
  have origin : SendMessage.ARM64.Origin c s :=
    ⟨basePC.trans u.pc.symm,stop.trans u.link.symm,entry,g.valid,a,top.symm,g.separate,
      data,u.work,u.peer,u.ep,m.read,m.context,m.write,m.image,m.exec,data.udp⟩
  exact ⟨⟨origin,m.prepare,m.encoder,m.queue,m.restore⟩,size,offset,m.rights,m.schedule⟩

end Discv5.RequestDispatch.ARM64
