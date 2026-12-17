import ImportedProofs.Discv5RequestStart.X86_64Boot
namespace Discv5.RequestStart.X86_64
open RequestDispatch
open Reply (upper)
open RequestDispatch.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode.X86_64 (fixedRegs)

open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}
variable {j : Fin 32}

def remaining (idx : Nat) := BitVec.ofNat 64 (32 - idx)

structure Pinned (l : Layout) (a : Args) (code : Address → Prop) (initial : Cpu) (idx : Nat) (next : Address) (s : Cpu) : Prop where
  pc : s.rip = next
  sp : s.regs.rsp-8#64 = l.sp
  work : s.regs.r15 = l.scratch.base
  slot : s.regs.r14 = (record l idx).base
  fixed : fixedRegs s = fixedRegs initial
  live : s.ms = none
  frame : Preserved l code (byteView (frameState initial).mem) (byteView s.mem)
  peer : s.regs.rbx = a.node
  kind : s.regs.rbp = a.kind
  count : s.regs.r12 = a.count
  dist : s.regs.r13 = a.distances

variable {idx : Nat} {q u : Address}

theorem Pinned.holds (h : Pinned l a code initial j.val q s) (o : Start l i a code initial) : Holding l j s :=
  ⟨o.arch,h.sp,h.work,h.slot,h.live,(congrArg (fun v => v.2.2.2.2.2) h.fixed).trans o.direction⟩

theorem Pinned.resume (h : Pinned l a code initial j.val q s)
    (back : Resumed s t u) (hold : Holding l j t)
    (preserved : Preserved l code (byteView s.mem) (byteView t.mem)) : Pinned l a code initial j.val u t := by
  refine ⟨back.pc,hold.sp,hold.work,hold.slot,back.fixed.trans h.fixed,hold.live,
    h.frame.trans preserved,?_,?_,?_,?_⟩
  · exact (back.saved.1).trans h.peer
  · exact (back.saved.2.1).trans h.kind
  · exact (back.saved.2.2.1).trans h.count
  · exact (back.saved.2.2.2.1).trans h.dist

structure Searching (l : Layout) (a : Args) (code : Address → Prop) (initial : Cpu) (idx : Nat) (next : Address) (s : Cpu) : Prop extends Pinned l a code initial idx next s where
  left : s.regs.rcx = (remaining idx)

end Discv5.RequestStart.X86_64
