import ImportedProofs.Discv5NodesSend.Index
import ImportedProofs.Discv5NodesSend.ARM64Copy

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

open PacketEncode.ARM64 (fixedRegs)

structure Held (l : Layout) (r : Request) (code : Address → Prop)
    (initial : State) (k : Nat) (a : Id) (s : State) : Prop where
  work : s.readReg64 (.gpr 28) = l.scratch.base
  idx : s.readReg64 (.gpr 19) = (index r k)
  limit : s.readReg64 (.gpr 20) = r.hi
  ptr : s.readReg64 (.gpr 23) = (atField l a.length)
  fixed : fixedRegs s = fixedRegs initial
  frame : PartialFrame l code r (pushed initial 6).mem s.mem
  stored : Stored s.mem l a

structure Here (l : Layout) (r : Request) (code : Address → Prop)
    (initial : State) (k : Nat) (a : Id) (j : Site) (s : State) : Prop extends Held l r code initial k a s where
  pc : s.pc = sitePC initial.pc j
  sp : s.sp = level l
  live : s.status = .Running

variable {k : Nat} {a : Id} {j : Site}

namespace Here
variable (w : Here l r code initial k a j s) (o : Start l i r code initial)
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

end Here

theorem Writing.begin (o : Start l i r code initial) (w : Writing l r code initial 18 r.first s)
    (platform : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true) :
    Replay initial.pc (continuation initial) s [mark initial.pc 18] (beginLoop initial.pc s) ∧
    Here l r code initial 0 r.first 19 (beginLoop initial.pc s) := by
  have run := begin_loop o.entry (w.cursor o platform)
  exact ⟨run.1,⟨w.work,w.lo,w.hi,w.ptr,w.fixed,w.frame,w.stored⟩,rfl,w.sp,w.live⟩

theorem Here.select (o : Start l i r code initial) (h : Here l r code initial k a 19 s)
    (platform : ∀ j : Site, s.mem.canExec (sitePC initial.pc j) 4 = true) :
    Replay initial.pc (continuation initial) s (selectTrace initial.pc) (tested initial.pc (index r k) r.hi s) ∧
    Here l r code initial k a (loopTarget (index r k) r.hi) (tested initial.pc (index r k) r.hi s) := by
  have path := select_run o.entry (h.cursor o platform) h.idx h.limit
  exact ⟨path.1,⟨h.work,h.idx,h.limit,h.ptr,h.fixed,h.frame,h.stored⟩,rfl,h.sp,h.live⟩

theorem advance_target (o : Start l i r code initial) (fit : k < r.records.length) :
    loopTarget (index r k) r.hi = 21 := by
  rw [loopTarget,if_neg (fun h => (Nat.ne_of_lt fit) ((o.source.complete fit.le).mp h))]

theorem exit_target (o : Start l i r code initial) :
    loopTarget (index r r.records.length) r.hi = 33 := by
  rw [loopTarget,if_pos ((o.source.complete (Nat.le_refl _)).mpr rfl)]

end Discv5.NodesSend.ARM64
