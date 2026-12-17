import ImportedProofs.Discv5LookupAdvance.Frames
import ImportedProofs.Discv5LookupAdvance.X86_64Identity
namespace Discv5.LookupAdvance.X86_64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.X86_64
open SendMessage (Layout)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure Across (s t : Cpu) : Prop where
  fixed : fixedRegs t = fixedRegs s
  lookup : t.regs.rbx = s.regs.rbx
  total : t.regs.rbp = s.regs.rbp
  pos : t.regs.r12 = s.regs.r12
  node : t.regs.r13 = s.regs.r13
  held : t.regs.r14 = s.regs.r14
  work : t.regs.r15 = s.regs.r15

structure Handoff (l : Layout) (code : Address → Prop)
    (s u : Cpu) (target back : Address) : Prop extends Across s u where
  pc : u.rip = target
  sp : u.regs.rsp = (level l)
  live : u.ms = none
  back : continuation u = back
  setup : Temporary l code (byteView s.mem) (byteView u.mem)

structure Pass (l : Layout) (code : Address → Prop)
    (s t : Cpu) (back : Address) : Prop extends Across s t where
  pc : t.rip = back
  sp : t.regs.rsp-8#64 = level l
  live : t.ms = none
  text : ∀ q, loan l code q → (byteView t.mem).read8 q = (byteView s.mem).read8 q

variable {u : Cpu} {target back prev : Address}

theorem Handoff.resume (h : Handoff l code s u target back)
    (g : Space l d (loan l code)) (ret : Returned u t)
    (save : ∀ q, loan l code q → (byteView t.mem).read8 q = (byteView u.mem).read8 q) :
    Pass l code s t back := by
  obtain ⟨r0,r1,r2,r3,r4,r5⟩ := ret.saved
  refine ⟨⟨ret.fixed.trans h.fixed,
    r0.trans h.lookup,
    r1.trans h.total,
    r2.trans h.pos,
    r3.trans h.node,
    r4.trans h.held,
    r5.trans h.work⟩,ret.pc.trans h.back,
    ?_,ret.running,fun q hit => (save q hit).trans (h.setup.text g q hit)⟩
  rw [ret.sp,BitVec.add_sub_cancel,h.sp]

theorem Pass.pins (a : Pass l code s t back) (h : Pinned l i code initial prev s) :
    Pinned l i code initial back t :=
  ⟨a.pc,a.sp,a.work.trans h.work,a.fixed.trans h.fixed,a.live,
    fun q hit miss => (a.text q hit).trans (h.frame q hit miss),a.lookup.trans h.lookup⟩

theorem Pass.focus (a : Pass l code s t back) (o : Start l i peers d code initial)
    (h : Focus l i code initial j progress prev s) : Focus l i code initial j progress back t := by
  refine ⟨⟨⟨a.pins h.toPinned,?_⟩,a.pos.trans h.posReg,
    a.total.trans h.totalReg,a.held.trans h.heldReg⟩,a.node.trans h.atNode⟩
  have slot : PacketEncode.SameBytes (byteView s.mem) (byteView t.mem) (outer l) :=
    ⟨o.envelope.outer_valid,fun q hit => a.text q (.inr hit)⟩
  have tag := h.tag
  rw [byteView_read64,h.toPinned.slot_base o] at tag
  rw [byteView_read64,(a.pins h.toPinned).slot_base o,slot.first (by rw [o.parent]; change 8 ≤ 80; decide)]
  exact tag

end Discv5.LookupAdvance.X86_64
