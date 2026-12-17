import ImportedProofs.Discv5NodesPack.X86_64Stream

namespace Discv5.NodesPack.X86_64
open SendMessage (Layout Input Word)
open NodesSend (Request Record)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {flag : Word} {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}


open PacketEncode.X86_64 (fixedRegs)

open NodesSend (Lease)
open NodesSend.X86_64 (RecordMapping recordAuthority)
variable {auth : MsgFinish.X86_64.Authority}

structure AtChild (l : Layout) (s : Cpu) : Prop where
  arch : l.isa = .x86_64
  sp : s.regs.rsp = level l
  live : s.ms = none
  direction : s.flags.df = false

theorem AtChild.align (h : AtChild l s) (g : Space l code) (v : l.Valid i) : s.regs.rsp.toNat % 16 = 8 := by
  have width : (Reply.upper l).bytes = 64 := by rw [Reply.upper,h.arch]
  have pre := v.stackAlign
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp,g.level_nat,show (NodesSend.outer l).bytes = (Reply.upper l).bytes from rfl,width]
  omega

theorem AtChild.slot (h : AtChild l s) (g : Space l code) :
    (⟨s.regs.rsp,8⟩ : Region).Valid := by
  have hi := g.top
  have link : l.linkBytes = 8 := by rw [Layout.linkBytes,h.arch]; rfl
  rw [h.sp]
  change (level l).toNat + 8 ≤ 2^64
  rw [g.level_nat]
  omega

variable {rec : Record}

structure RecordArgs (l : Layout) (rec : Record) (s : Cpu) : Prop extends AtChild l s where
  work : Discv5.Model.ResultRecord.X86_64.scratch s = l.scratch.base
  selector : Discv5.Model.ResultRecord.X86_64.selected s = rec.selector
  lease : Lease l (byteView s.mem) rec

namespace RecordArgs
variable (h : RecordArgs l rec s)
include h

theorem state : Discv5.Model.ResultRecord.X86_64.stateBase s = l.state := by
  rw [Discv5.Model.ResultRecord.X86_64.stateBase,h.work,byteView_read64]
  exact h.lease.state

theorem pair : Discv5.Model.ResultRecord.X86_64.outcome s = (rec.ptr l,rec.size) := by
  rw [Discv5.Model.ResultRecord.X86_64.outcome,h.work,h.selector]
  have same : s.mem.readSize .q = (byteView s.mem).read64 := by
    funext a
    exact byteView_read64 _ _
  rw [same]
  exact h.lease.pair

theorem enter (g : Space l code) (v : l.Valid i) (m : RecordMapping auth s) :
    Discv5.Requirements.ResultRecord.X86_64.Entry (recordAuthority auth) s := by
  refine ⟨m.loaded,m.codeValid,m.codeExecutable,h.live,h.align g v,h.direction,h.slot g,m.stackRead,
    m.returnCanonical,m.returnExecutable,m.returnOutside,?_,?_,m.localRead,m.slotRead,?_,?_⟩
  · intro _
    rw [Discv5.Requirements.ResultRecord.X86_64.contextExtent,Discv5.Requirements.ResultRecord.X86_64.stateExtent,h.work,h.state]
    exact Lease.localValid v
  · intro nz
    rw [Discv5.Requirements.ResultRecord.X86_64.slotExtent,h.selector]
    exact (h.lease.slot (h.selector ▸ nz)).1
  · intro z
    rw [h.state,byteView_read64]
    exact h.lease.localLength (h.selector ▸ z)
  · intro nz
    rw [h.selector,byteView_read64]
    exact h.lease.slotLength (h.selector ▸ nz)

theorem returned {xs} (entry : Discv5.Requirements.ResultRecord.X86_64.Entry (recordAuthority auth) s)
    (run : Discv5.Requirements.ResultRecord.X86_64.Completed s t xs) :
    t.regs.rax = rec.ptr l ∧ t.regs.rdx = rec.size := by
  have eq := links.record.reference (recordAuthority auth) s t xs entry run
  rw [h.pair] at eq
  exact Prod.mk.inj eq

end RecordArgs
end Discv5.NodesPack.X86_64
