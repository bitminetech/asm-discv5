import ImportedProofs.Discv5Reply.RISCV64Host
import ImportedProofs.Discv5RequestDispatch.RISCV64Public

noncomputable section

namespace Discv5.RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}

open Reply (loan)
open Discv5.Bucket.RISCV64 (stackPointer)

variable {code : Address → Prop}

theorem establish {c : SendMessage.RISCV64.Context p l i (loan l code)} {dest ret : Address}
    (g : Space l i code) (a : l.isa = .riscv64)
    (basePC : c.base = dest) (stop : c.stop = ret)
    (u : Reply.RISCV64.Parameters l dest ret s)
    (data : SendMessage.Inputs (ramView p s) l i)
    (size : (ramView p s).read64 l.scratch.base = BitVec.ofNat 64 l.scratch.bytes)
    (offset : (ramView p s).read64 (l.actions.base+8) = 24)
    (m : SendMessage.RISCV64.ReplyHost g.valid c s) :
    SendMessage.RISCV64.Interface c s := by
  have pc := u.pc.trans (congrArg some basePC.symm)
  have top : stackPointer s = l.sp := by unfold stackPointer; rw [u.sp]; rfl
  have stack : s.regs.get? .x2 = some (stackPointer s) := u.sp.trans (congrArg some top.symm)
  have room : 112 ≤ l.depth := by rw [Layout.depth_exact,a]; decide
  have low : 112 ≤ (stackPointer s).toNat := top.symm ▸ room.trans g.valid.stackRoom
  have aligned : (stackPointer s).toNat % 16 = 0 := by
    rw [top,g.valid.stackAlign,Layout.linkBytes,a]
    rfl
  have entry : SendMessage.RISCV64.SaveEntry p s c.base :=
    ⟨pc,stack,low,aligned,u.saved,m.callerValid,m.alignment,m.outside,m.callerLoaded,
      m.mode,m.fetchRam,m.stackWriteRam,m.normal,m.contiguous,m.disjoint⟩
  have origin : SendMessage.RISCV64.Origin c s :=
    ⟨stop.trans u.link.symm,entry,g.valid,a,top.symm,g.separate,
      data,u.work,u.peer,u.ep,m.distinct,m.map,m.access,m.store,m.image,m.unique,m.align,m.even,m.profile,data.udp⟩
  exact ⟨⟨origin,m.prepare,m.encoder,m.queue,m.restore⟩,size,offset,m.rights,m.ordinary,m.schedule⟩

end Discv5.RequestDispatch.RISCV64
