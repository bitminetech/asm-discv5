import ImportedProofs.Discv5LookupAdvance.Frames
import ImportedProofs.Discv5LookupAdvance.ARM64Reserved
namespace Discv5.LookupAdvance.ARM64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.ARM64
open SendMessage (Layout)
open Arm64
open Discv5.Baseline
open PacketEncode.ARM64 (fixedRegs)

open Discv5.Bucket.ARM64 (continuation)

open Discv5.Bucket.ARM64 (pushed stack Access setupTrace savedBytes saved_length)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {peers : Peers} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {j : Fin 16} {cand : Candidate} {progress : Progress}

structure Across (s t : State) : Prop where
  fixed : fixedRegs t = fixedRegs s
  lookup : t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19)
  total : t.readReg64 (.gpr 20) = s.readReg64 (.gpr 20)
  pos : t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21)
  node : t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22)
  held : t.readReg64 (.gpr 23) = s.readReg64 (.gpr 23)
  tag : t.readReg64 (.gpr 24) = s.readReg64 (.gpr 24)
  work : t.readReg64 (.gpr 28) = s.readReg64 (.gpr 28)

structure Handoff (l : Layout) (code : Address → Prop)
    (s u : State) (target back : Address) : Prop extends Across s u where
  pc : u.pc = target
  sp : u.sp = (level l)
  live : u.status = .Running
  back : continuation u = back
  setup : Temporary l code s.mem u.mem

structure Pass (l : Layout) (code : Address → Prop)
    (s t : State) (back : Address) : Prop extends Across s t where
  pc : t.pc = back
  sp : t.sp = (level l)
  live : t.status = .Running
  text : ∀ q, loan l code q → t.mem.read8 q = s.mem.read8 q

variable {u : State} {target back prev : Address}

theorem Handoff.resume (h : Handoff l code s u target back)
    (g : Space l d (loan l code)) (ret : Returned u t)
    (save : ∀ q, loan l code q → t.mem.read8 q = u.mem.read8 q) :
    Pass l code s t back := by
  refine ⟨⟨ret.fixed.trans h.fixed,
    (ret.saved 19 (by decide) (by decide)).trans h.lookup,
    (ret.saved 20 (by decide) (by decide)).trans h.total,
    (ret.saved 21 (by decide) (by decide)).trans h.pos,
    (ret.saved 22 (by decide) (by decide)).trans h.node,
    (ret.saved 23 (by decide) (by decide)).trans h.held,
    (ret.saved 24 (by decide) (by decide)).trans h.tag,
    (ret.saved 28 (by decide) (by decide)).trans h.work⟩,ret.pc.trans h.back,
    ret.sp.trans h.sp,ret.running,fun q hit => (save q hit).trans (h.setup.text g q hit)⟩

theorem Pass.pins (a : Pass l code s t back) (h : Pinned l i code initial prev s) :
    Pinned l i code initial back t :=
  ⟨a.pc,a.sp,a.work.trans h.work,a.fixed.trans h.fixed,a.live,
    fun q hit => (a.text q hit).trans (h.frame q hit),a.lookup.trans h.lookup⟩

theorem Pass.focus (a : Pass l code s t back) (_o : Start l i peers d code initial)
    (h : Focus l i code initial j progress prev s) : Focus l i code initial j progress back t := by
  exact ⟨⟨⟨a.pins h.toPinned,a.tag.trans h.tag⟩,a.pos.trans h.posReg,
    a.total.trans h.totalReg,a.held.trans h.heldReg⟩,a.node.trans h.atNode⟩

end Discv5.LookupAdvance.ARM64
