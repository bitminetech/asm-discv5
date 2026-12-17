import ImportedProofs.Discv5LookupStart.Child
import ImportedProofs.Discv5LookupStart.RISCV64Begin
noncomputable section

namespace Discv5.LookupStart.RISCV64
open RequestDispatch
open Reply (upper)
open NodesSend (level nested)
open CandidateInsert (Candidate)
open RequestDispatch.RISCV64
open SendMessage (Layout)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (stackPointer)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 32000
set_option maxHeartbeats 3000000

variable {l : Layout} {i : Input} {book : Directory} {d : SendMessage.Input} {code : Address → Prop}
variable {initial s t : Machine} {p : Placement} {base : Address}
variable {k : Fin 4} {n : Nat} {q : Address}
open LookupAdvance (StateAt Identified lookupArea lookup_inside LookupEdit)

abbrev Returned := LookupAdvance.RISCV64.Returned

structure Across (s t : Machine) : Prop where
  fixed : fixedRegs t = fixedRegs s
  lookup : t.regs.get? .x9 = s.regs.get? .x9
  total : t.regs.get? .x18 = s.regs.get? .x18
  pos : t.regs.get? .x19 = s.regs.get? .x19
  node : t.regs.get? .x20 = s.regs.get? .x20
  held : t.regs.get? .x21 = s.regs.get? .x21
  tag : t.regs.get? .x22 = s.regs.get? .x22
  work : t.regs.get? .x26 = s.regs.get? .x26

structure Handoff (p : Placement) (l : Layout) (code : Address → Prop)
    (s u : Machine) (target back : Address) : Prop extends Across s u where
  pc : u.regs.get? .PC = some target
  sp : u.regs.get? .x2 = some (top l)
  live : Known u
  back : link u = back
  setup : Setup l code (ramView p s) (ramView p u)

structure Pass (p : Placement) (l : Layout) (code : Address → Prop)
    (s t : Machine) (back : Address) : Prop extends Across s t where
  pc : t.regs.get? .PC = some back
  sp : t.regs.get? .x2 = some (top l)
  live : Known t
  text : ∀ q, borrow l code q → (ramView p t).read8 q = (ramView p s).read8 q

variable {u : Machine} {target back prev : Address}

theorem Handoff.resume (h : Handoff p l code s u target back)
    (ret : Returned u t)
    (save : ∀ q, borrow l code q → (ramView p t).read8 q = (ramView p u).read8 q) :
    Pass p l code s t back := by
  refine ⟨⟨ret.fixed.trans h.fixed,
    (ret.saved 2 (by decide)).trans h.lookup,
    (ret.saved 3 (by decide)).trans h.total,
    (ret.saved 4 (by decide)).trans h.pos,
    (ret.saved 5 (by decide)).trans h.node,
    (ret.saved 6 (by decide)).trans h.held,
    (ret.saved 7 (by decide)).trans h.tag,
    (ret.saved 11 (by decide)).trans h.work⟩,ret.pc.trans (congrArg some h.back),
    ret.sp.trans h.sp,?_,fun q hit => (save q hit).trans (h.setup q (.inl hit))⟩
  intro k hk
  rw [ret.saved k hk]
  exact h.live k hk

theorem Pass.pins (a : Pass p l code s t back) (h : Pinned p base l code initial prev s) :
    Pinned p base l code initial back t :=
  ⟨a.pc,a.sp,a.work.trans h.work,a.fixed.trans h.fixed,a.live,
    fun q hit => (a.text q hit).trans (h.frame q hit),a.lookup.trans h.target⟩

theorem Pass.select (a : Pass p l code s t back) (h : Selected p base l code initial k prev s) :
    Selected p base l code initial k back t := ⟨a.pins h.toPinned,a.total.trans h.loc⟩

theorem Pass.scan (a : Pass p l code s t back) (h : Scan p base l code initial k n prev s) :
    Scan p base l code initial k n back t :=
  ⟨a.select h.toSelected,a.node.trans h.node,a.held.trans h.count⟩

end Discv5.LookupStart.RISCV64
