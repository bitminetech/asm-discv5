import ImportedProofs.Discv5NodesSend.Borrow
import ImportedProofs.Discv5NodesSend.ARM64Append
import ImportedProofs.Discv5NodesSend.ARM64Prefix

namespace Discv5.NodesSend.ARM64
open SendMessage (Layout Input Word)
open Arm64
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : State}

namespace Start
variable (o : Start l i r code initial)
include o

omit o in
theorem called_frame : CallFrame l code (pushed initial 6).mem (first initial).mem :=
  fun _ _ _ => rfl

end Start

theorem Start.loaded (o : Start l i r code initial)
    (same : ∀ q, code q → s.mem.read8 q = initial.mem.read8 q)
    (exec : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true)
    : ImageLoaded initial.pc s.mem := by
  intro j
  obtain ⟨align,_,word⟩ := o.entry.callerImage j
  refine ⟨align,exec j,Eq.trans ?_ word⟩
  have byte (k : Nat) (fit : k < 4) :
      s.mem.read8 (sitePC initial.pc j+BitVec.ofNat 64 k) =
      initial.mem.read8 (sitePC initial.pc j+BitVec.ofNat 64 k) := by
    apply same
    apply o.image
    unfold sitePC
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact Bucket.ARM64.offset_in o.entry.callerCodeValid
      (by change 4*j.val+k < 176; have := j.isLt; omega)
  have zero := byte 0 (by decide)
  simp only [BitVec.add_zero] at zero
  simp only [Memory.read32,BitVec.add_zero,zero,byte 1 (by decide),byte 2 (by decide),byte 3 (by decide)]

open Discv5.PacketEncode.ARM64 (fixedRegs)

structure Writing (l : Layout) (r : Request) (code : Address → Prop)
    (initial : State) (j : Site) (a : Id) (s : State) : Prop where
  pc : s.pc = sitePC initial.pc j
  sp : s.sp = level l
  work : s.readReg64 (.gpr 28) = l.scratch.base
  lo : s.readReg64 (.gpr 19) = r.lo
  hi : s.readReg64 (.gpr 20) = r.hi
  total : s.readReg64 (.gpr 21) = r.total
  size : s.readReg64 (.gpr 22) = r.size
  fixed : fixedRegs s = fixedRegs initial
  live : s.status = .Running
  ptr : s.readReg64 .x0 = atField l a.length
  frame : PartialFrame l code r (pushed initial 6).mem s.mem
  stored : Stored s.mem l a

structure Prepared (l : Layout) (r : Request) (code : Address → Prop)
    (initial : State) (j : Site) (a : Id) (s : State) : Prop where
  back : s.readReg64 .lr = sitePC initial.pc j
  work : s.readReg64 (.gpr 28) = l.scratch.base
  lo : s.readReg64 (.gpr 19) = r.lo
  hi : s.readReg64 (.gpr 20) = r.hi
  total : s.readReg64 (.gpr 21) = r.total
  size : s.readReg64 (.gpr 22) = r.size
  fixed : fixedRegs s = fixedRegs initial
  frame : PartialFrame l code r (pushed initial 6).mem s.mem
  stored : Stored s.mem l a

variable {j : Site} {a : Id}

namespace Writing
variable (w : Writing l r code initial j a s) (o : Start l i r code initial)
include w o

theorem stable_data : Reply.Stable l initial.mem s.mem :=
  stable o.space o.save w.frame

theorem source : Source s.mem l r := o.source.keep o.space o.save w.frame

theorem input : Reply.Before s.mem l i :=
  OnTalkReq.before o.space.inner.valid o.input (w.stable_data o)

theorem text (q) (hit : code q) : s.mem.read8 q = initial.mem.read8 q := by
  obtain ⟨f,m,z⟩ := o.space.text (.inl hit)
  exact (w.frame q f m z).trans (o.save _ f (o.space.separate _ hit))

theorem cursor (exec : ∀ k : Site, s.mem.canExec (sitePC initial.pc k) 4 = true) : Cursor initial j s :=
  ⟨w.pc,w.live,o.loaded (s := s) (w.text o) exec⟩

end Writing

end Discv5.NodesSend.ARM64
