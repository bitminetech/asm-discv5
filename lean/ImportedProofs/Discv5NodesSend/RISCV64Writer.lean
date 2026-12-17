import ImportedProofs.Discv5NodesSend.Borrow
import ImportedProofs.Discv5NodesSend.RISCV64Append
import ImportedProofs.Discv5NodesSend.RISCV64Prefix

noncomputable section

namespace Discv5.NodesSend.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.Baseline
open PacketEncode (SameBytes)
open Sail.ConcurrencyInterfaceV1
open Discv5.RISCV64.LinkedFetch
open Discv5.NodeAdd.RISCV64 (Kept branchState)
open Discv5.Bucket.RISCV64 (advanceData stackPointer)
open Discv5.LogDistance.RISCV64 (link)

open Discv5.Bucket.RISCV64 (stack pushState savedGpr Access Frame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxRecDepth 28000
set_option maxHeartbeats 2000000

variable {l : Layout} {i : Input} {r : Request} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

namespace Start
variable (o : Start p base l i r code initial)
include o

omit o in
theorem called_frame : CallFrame l code (ramView p (pushState p initial base 13)) (ramView p (first p base initial l r)) :=
  fun _ _ _ => rfl

end Start

open Discv5.PacketEncode.RISCV64 (fixedRegs)

def Carried (s : Machine) := ∀ j < 13, j ≠ 0 → ∃ w, savedGpr s j = some w

def DataReg (u : Register) := u ≠ .PC ∧ u ≠ .x1 ∧ u ≠ .nextPC ∧ u ≠ .x5 ∧
  u ≠ .x10 ∧ u ≠ .x11 ∧ u ≠ .x12 ∧ u ≠ .x17

theorem Carried.transfer (h : Carried s)
    (keep : ∀ u, DataReg u → t.regs.get? u = s.regs.get? u) : Carried t := by
  intro j hj nz
  obtain ⟨v,hv⟩ := h j hj nz
  refine ⟨v,Eq.trans ?_ hv⟩
  have split : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact keep .x8 (by unfold DataReg; decide)
  · exact keep .x9 (by unfold DataReg; decide)
  · exact keep .x18 (by unfold DataReg; decide)
  · exact keep .x19 (by unfold DataReg; decide)
  · exact keep .x20 (by unfold DataReg; decide)
  · exact keep .x21 (by unfold DataReg; decide)
  · exact keep .x22 (by unfold DataReg; decide)
  · exact keep .x23 (by unfold DataReg; decide)
  · exact keep .x24 (by unfold DataReg; decide)
  · exact keep .x25 (by unfold DataReg; decide)
  · exact keep .x26 (by unfold DataReg; decide)
  · exact keep .x27 (by unfold DataReg; decide)

structure Writing (p : Placement) (base : Address) (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Machine) (j : SiteIndex) (a : Id) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC base j)
  sp : s.regs.get? .x2 = some (level l)
  work : s.regs.get? .x26 = some l.scratch.base
  lo : s.regs.get? .x9 = some r.lo
  hi : s.regs.get? .x18 = some r.hi
  total : s.regs.get? .x19 = some r.total
  size : s.regs.get? .x20 = some r.size
  fixed : fixedRegs s = fixedRegs initial
  ptr : s.regs.get? .x10 = some (atField l a.length)
  frame : PartialFrame l code r (ramView p (pushState p initial base 13)) (ramView p s)
  stored : Stored (ramView p s) l a
  carried : Carried s

structure Prepared (p : Placement) (base : Address) (l : Layout) (r : Request) (code : Address → Prop)
    (initial : Machine) (j : SiteIndex) (a : Id) (s : Machine) : Prop where
  back : s.regs.get? .x1 = some (sitePC base j)
  work : s.regs.get? .x26 = some l.scratch.base
  lo : s.regs.get? .x9 = some r.lo
  hi : s.regs.get? .x18 = some r.hi
  total : s.regs.get? .x19 = some r.total
  size : s.regs.get? .x20 = some r.size
  fixed : fixedRegs s = fixedRegs initial
  frame : PartialFrame l code r (ramView p (pushState p initial base 13)) (ramView p s)
  stored : Stored (ramView p s) l a
  carried : Carried s

variable {j : SiteIndex} {a : Id}

namespace Writing
variable (w : Writing p base l r code initial j a s) (o : Start p base l i r code initial)
include w o

theorem stable_data : Reply.Stable l (ramView p initial) (ramView p s) :=
  stable o.space o.save w.frame

theorem source : Source (ramView p s) l r := o.source.keep o.space o.save w.frame

theorem input : Reply.Before (ramView p s) l i :=
  OnTalkReq.before o.space.inner.valid o.input (w.stable_data o)

theorem text (q) (hit : code q) : (ramView p s).read8 q = (ramView p initial).read8 q := by
  obtain ⟨f,m,z⟩ := o.space.text (.inl hit)
  exact (w.frame q f m z).trans (o.save _ f (o.space.separate _ hit))

end Writing

end Discv5.NodesSend.RISCV64
