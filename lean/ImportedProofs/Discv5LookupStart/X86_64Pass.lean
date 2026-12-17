import ImportedProofs.Discv5LookupStart.Child
import ImportedProofs.Discv5LookupStart.X86_64Begin
namespace Discv5.LookupStart.X86_64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

abbrev Returned := LookupAdvance.X86_64.Returned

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
  sp : u.regs.rsp = (top l - 8#64)
  live : u.ms = none
  back : continuation u = back
  setup : Setup l code (byteView s.mem) (byteView u.mem)

structure Pass (l : Layout) (code : Address → Prop)
    (s t : Cpu) (back : Address) : Prop extends Across s t where
  pc : t.rip = back
  sp : t.regs.rsp = top l
  live : t.ms = none
  text : ∀ q, borrow l code q → (byteView t.mem).read8 q = (byteView s.mem).read8 q

variable {u : Cpu} {target back prev : Address}

theorem Handoff.resume (h : Handoff l code s u target back)
    (ret : Returned u t)
    (save : ∀ q, borrow l code q → (byteView t.mem).read8 q = (byteView u.mem).read8 q) :
    Pass l code s t back := by
  obtain ⟨r0,r1,r2,r3,r4,r5⟩ := ret.saved
  refine ⟨⟨ret.fixed.trans h.fixed,
    r0.trans h.lookup,
    r1.trans h.total,
    r2.trans h.pos,
    r3.trans h.node,
    r4.trans h.held,
    r5.trans h.work⟩,ret.pc.trans h.back,
    ?_,ret.running,fun q hit => (save q hit).trans (h.setup q (.inl hit))⟩
  rw [ret.sp,h.sp,BitVec.sub_add_cancel]

theorem Pass.pins (a : Pass l code s t back) (h : Pinned l code initial prev s) :
    Pinned l code initial back t :=
  ⟨a.pc,a.sp,a.work.trans h.work,a.fixed.trans h.fixed,a.live,
    fun q hit => (a.text q hit).trans (h.frame q hit),a.lookup.trans h.target⟩

theorem Pass.select (a : Pass l code s t back) (h : Selected l code initial k prev s) :
    Selected l code initial k back t := ⟨a.pins h.toPinned,a.total.trans h.loc⟩

theorem Pass.scan (a : Pass l code s t back) (h : Scan l code initial k n prev s) :
    Scan l code initial k n back t :=
  ⟨a.select h.toSelected,a.node.trans h.node,a.held.trans h.count⟩

end Discv5.LookupStart.X86_64
