import ImportedProofs.Discv5LookupStart.Child
import ImportedProofs.Discv5LookupStart.ARM64Begin
namespace Discv5.LookupStart.ARM64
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

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : State}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

abbrev Returned := LookupAdvance.ARM64.Returned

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
  sp : u.sp = (top l)
  live : u.status = .Running
  back : continuation u = back
  setup : Setup l code s.mem u.mem

structure Pass (l : Layout) (code : Address → Prop)
    (s t : State) (back : Address) : Prop extends Across s t where
  pc : t.pc = back
  sp : t.sp = (top l)
  live : t.status = .Running
  text : ∀ q, borrow l code q → t.mem.read8 q = s.mem.read8 q

variable {u : State} {target back prev : Address}

theorem Handoff.resume (h : Handoff l code s u target back)
    (ret : Returned u t)
    (save : ∀ q, borrow l code q → t.mem.read8 q = u.mem.read8 q) :
    Pass l code s t back := by
  refine ⟨⟨ret.fixed.trans h.fixed,
    (ret.saved 19 (by decide) (by decide)).trans h.lookup,
    (ret.saved 20 (by decide) (by decide)).trans h.total,
    (ret.saved 21 (by decide) (by decide)).trans h.pos,
    (ret.saved 22 (by decide) (by decide)).trans h.node,
    (ret.saved 23 (by decide) (by decide)).trans h.held,
    (ret.saved 24 (by decide) (by decide)).trans h.tag,
    (ret.saved 28 (by decide) (by decide)).trans h.work⟩,ret.pc.trans h.back,
    ret.sp.trans h.sp,ret.running,fun q hit => (save q hit).trans (h.setup q (.inl hit))⟩

theorem Pass.pins (a : Pass l code s t back) (h : Pinned l code initial prev s) :
    Pinned l code initial back t :=
  ⟨a.pc,a.sp,a.work.trans h.work,a.fixed.trans h.fixed,a.live,
    fun q hit => (a.text q hit).trans (h.frame q hit),a.lookup.trans h.target⟩

theorem Pass.select (a : Pass l code s t back) (h : Selected l code initial k prev s) :
    Selected l code initial k back t := ⟨a.pins h.toPinned,a.total.trans h.loc⟩

theorem Pass.scan (a : Pass l code s t back) (h : Scan l code initial k n prev s) :
    Scan l code initial k n back t :=
  ⟨a.select h.toSelected,a.node.trans h.node,a.held.trans h.count⟩

end Discv5.LookupStart.ARM64
