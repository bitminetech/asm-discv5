import ImportedProofs.Discv5NodesSend.Index
import ImportedProofs.Discv5NodesSend.X86_64Copy

namespace Discv5.NodesSend.X86_64
open SendMessage (Layout Input Word)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Discv5.NodeAdd.X86_64 (continuation)

open Discv5.NodeAdd.X86_64 (Access)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {initial s t : Cpu} {auth : MsgFinish.X86_64.Authority}

open PacketEncode.X86_64 (fixedRegs)

structure Held (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Cpu) (k : Nat) (a : Id) (s : Cpu) : Prop where
  work : s.regs.r15 = l.scratch.base
  idx : s.regs.rbx = (index r k)
  limit : s.regs.rbp = r.hi
  ptr : s.regs.r14 = (atField l a.length)
  fixed : fixedRegs s = fixedRegs initial
  frame : PartialFrame l code r (byteView (frameState initial).mem) (byteView s.mem)
  stored : Stored (byteView s.mem) l a

structure Here (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Cpu) (k : Nat) (a : Id) (j : Site) (s : Cpu) : Prop extends Held l r code initial k a s where
  pc : s.rip = sitePC initial.rip j
  sp : s.regs.rsp = (stack initial).base
  live : s.ms = none
  df : s.flags.df = false

variable {k : Nat} {a : Id} {j : Site}

namespace Here
variable (w : Here l r code initial k a j s) (o : Start l i r code initial)
include w o

theorem stable_data : Reply.Stable l (byteView initial.mem) (byteView s.mem) :=
  stable o.space o.save w.frame

theorem source : Source (byteView s.mem) l r := o.source.keep o.space o.save w.frame

theorem input : Reply.Before (byteView s.mem) l i :=
  OnTalkReq.before o.space.inner.valid o.input (w.stable_data o)

theorem text (q) (hit : code q) : (byteView s.mem).read8 q = (byteView initial.mem).read8 q := by
  obtain ⟨f,m,z⟩ := o.space.text (.inl hit)
  exact (w.frame q f m z).trans (o.save _ f (o.space.separate _ hit))

theorem cursor : Cursor initial j s :=
  ⟨w.pc,w.live,o.loaded (s := s) (w.text o)⟩

end Here

theorem Writing.begin (o : Start l i r code initial) (w : Writing l r code initial 20 r.first s) :
    Replay initial.rip (continuation initial) s [event initial.rip 20] (beginLoop initial.rip s) ∧
    Here l r code initial 0 r.first 21 (beginLoop initial.rip s) := by
  have run := begin_loop o.entry (w.cursor o)
  exact ⟨run.1,⟨w.work,w.lo,w.hi,w.ptr,w.fixed,w.frame,w.stored⟩,rfl,w.sp,w.live,w.df⟩

theorem Here.select (o : Start l i r code initial) (h : Here l r code initial k a 21 s) :
    Replay initial.rip (continuation initial) s (selectTrace initial.rip) (tested initial.rip (index r k) r.hi s) ∧
    Here l r code initial k a (loopTarget (index r k) r.hi) (tested initial.rip (index r k) r.hi s) := by
  have path := select_run o.entry (h.cursor o) h.idx h.limit o.exitValid
  exact ⟨path.1,⟨h.work,h.idx,h.limit,h.ptr,h.fixed,h.frame,h.stored⟩,rfl,h.sp,h.live,h.df⟩

theorem advance_target (o : Start l i r code initial) (fit : k < r.records.length) :
    loopTarget (index r k) r.hi = 23 := by
  rw [loopTarget,if_neg (fun h => (Nat.ne_of_lt fit) ((o.source.complete fit.le).mp h))]

theorem exit_target (o : Start l i r code initial) :
    loopTarget (index r r.records.length) r.hi = 32 := by
  rw [loopTarget,if_pos ((o.source.complete (Nat.le_refl _)).mpr rfl)]

end Discv5.NodesSend.X86_64
