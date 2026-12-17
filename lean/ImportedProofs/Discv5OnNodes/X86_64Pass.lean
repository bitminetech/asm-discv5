import ImportedProofs.Discv5OnPong.Loans
import ImportedProofs.Discv5OnNodes.X86_64Recover
namespace Discv5.OnNodes.X86_64
open OnPong (Bounds top own borrow reserve outer Setup SaveFrame Below in_word offset_record
  Query shape Decoded hdr records header_in field number width readId counts scratch_size)
open RequestDispatch
open SendMessage (Layout Word)
open PacketEncode (SameBytes)
open LookupAdvance (Unchanged)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Cpu}
variable {n j : Nat} {q : Address}

structure AtChild (l : Layout) (u : Cpu) : Prop where
  sp : u.regs.rsp = (top l - 8#64)
  live : u.ms = none
  direction : u.flags.df = false

structure Handoff (l : Layout) (code : Address → Prop) (initial s u : Cpu)
    (target back : Address) : Prop extends AtChild l u where
  pc : u.rip = target
  back : continuation u = back
  setup : Setup l code (byteView s.mem) (byteView u.mem)
  work : u.regs.r15 = l.scratch.base
  fixed : fixedRegs u = fixedRegs initial
  frame : Retained l code (byteView (frameState initial).mem) (byteView u.mem)

variable {u : Cpu} {target back prev : Address}

theorem Handoff.resume (h : Handoff l code initial s u target back)
    (ret : Returned u t)
    (save : ∀ q, borrow l code q → (byteView t.mem).read8 q = (byteView u.mem).read8 q) :
Pinned l code initial back t := by
  refine ⟨ret.pc.trans h.back,?_,ret.saved.2.2.2.2.2.trans h.work,
    ret.fixed.trans h.fixed,ret.running,?_⟩
  · rw [ret.sp,h.sp,BitVec.sub_add_cancel]
  · intro q hit
    exact (save q (hit.imp_right And.left)).trans (h.frame q hit)

open Bucket.X86_64 (read_write_word writeN_outside)

theorem pushed_link (o : Start l i d code initial) (sp : s.regs.rsp = top l)
    (next : Address) :
    Setup l code (byteView s.mem) (byteView (s.mem.writeSize .q (s.regs.rsp-8#64) next)) := by
  intro z protect
  apply writeN_outside s.mem (s.regs.rsp-8#64) z next 8
  intro k hk eq
  apply o.envelope.link_free o.retire o.arch protect
  rw [eq,sp]
  exact in_word (o.envelope.link_inside o.arch).1 hk

theorem df (o : Start l i d code initial) (eq : fixedRegs s = fixedRegs initial) :
    s.flags.df = false := by
  simp only [fixedRegs,Crypto.X86_64.platformState,Prod.mk.injEq] at eq
  exact eq.2.2.2.2.2.trans o.direction

end Discv5.OnNodes.X86_64
