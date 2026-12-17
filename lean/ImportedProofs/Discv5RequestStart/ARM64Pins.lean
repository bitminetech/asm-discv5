import ImportedProofs.Discv5RequestStart.ARM64Boot
namespace Discv5.RequestStart.ARM64
open RequestDispatch
open Reply (upper)
open RequestDispatch.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {a : Args} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 32}

def remaining (idx : Nat) := BitVec.ofNat 64 (32 - idx)

structure Pinned (l : Layout) (a : Args) (code : Address → Prop) (initial : State) (idx : Nat) (next : Address) (s : State) : Prop where
  pc : s.pc = next
  sp : s.sp = l.sp
  work : s.readReg64 (.gpr 28) = l.scratch.base
  slot : s.readReg64 (.gpr 23) = (record l idx).base
  fixed : fixedRegs s = fixedRegs initial
  live : s.status = .Running
  frame : Preserved l code (pushed initial 6).mem s.mem
  peer : s.readReg64 (.gpr 19) = a.node
  kind : s.readReg64 (.gpr 20) = a.kind
  count : s.readReg64 (.gpr 21) = a.count
  dist : s.readReg64 (.gpr 22) = a.distances

variable {idx : Nat} {q u : Address}

theorem Pinned.holds (h : Pinned l a code initial j.val q s) (o : Start l i a code initial) : Holding l j s :=
  ⟨o.arch,h.sp,h.work,h.slot,h.live⟩

theorem Pinned.resume (h : Pinned l a code initial j.val q s)
    (back : Resumed s t u) (hold : Holding l j t)
    (preserved : Preserved l code s.mem t.mem) : Pinned l a code initial j.val u t := by
  refine ⟨back.pc,hold.sp,hold.work,hold.slot,back.fixed.trans h.fixed,hold.live,
    h.frame.trans preserved,?_,?_,?_,?_⟩
  · exact (back.saved 19 (by decide) (by decide)).trans h.peer
  · exact (back.saved 20 (by decide) (by decide)).trans h.kind
  · exact (back.saved 21 (by decide) (by decide)).trans h.count
  · exact (back.saved 22 (by decide) (by decide)).trans h.dist

structure Searching (l : Layout) (a : Args) (code : Address → Prop) (initial : State) (idx : Nat) (next : Address) (s : State) : Prop extends Pinned l a code initial idx next s where
  left : s.readReg64 (.gpr 24) = (remaining idx)

end Discv5.RequestStart.ARM64
