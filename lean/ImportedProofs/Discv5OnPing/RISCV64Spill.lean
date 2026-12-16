import ImportedProofs.Discv5OnPing.RISCV64Start

noncomputable section

namespace Discv5.OnPing.RISCV64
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

theorem first_reg (p : Placement) (base : Address) (initial : Machine) (l : Layout)
    (j : Register) (pc : j ≠ .PC) (ra : j ≠ .x1) (np : j ≠ .nextPC) (work : j ≠ .x26) (index : j ≠ .x11) :
    (first p base initial l).regs.get? j = (pushState p initial base 13).regs.get? j := by
  unfold first fieldCall called
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
    advance_other _ _ _ _ _ pc index np,advance_other _ _ _ _ _ pc work np]

theorem first_link (p : Placement) (base : Address) (initial : Machine) (l : Layout) :
    (first p base initial l).regs.get? .x1 = some (sitePC base 17) := by
  unfold first fieldCall called
  rw [read_put_other _ _ _ _ (by decide),read_put]

theorem first_work (p : Placement) (base : Address) (initial : Machine) (l : Layout) :
    (first p base initial l).regs.get? .x26 = some l.scratch.base := by
  unfold first fieldCall called advanceData
  repeat rw [read_put_other _ _ _ _ (by decide)]
  rw [read_put]

namespace Start
variable (o : Start p base l i r code initial)
include o

theorem initial_regs :
    (first p base initial l).regs.get? .x2 = some (level l) ∧
    (first p base initial l).regs.get? .x10 = some l.scratch.base := by
  constructor
  all_goals rw [first_reg _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
  · exact (setup_cursor p initial base).2.1.trans (congrArg some o.sp)
  · exact (setup_cursor p initial base).2.2.2.1.trans o.work

theorem saved_present : ∀ j < 13, ∃ w, savedGpr (first p base initial l) j = some w := by
  intro j hj
  have set : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases set with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,first_link _ _ _ _⟩
  · obtain ⟨w,h⟩ := o.entry.saved 1 (by decide)
    exact ⟨w,(first_reg p base initial l .x8 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x8 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 2 (by decide)
    exact ⟨w,(first_reg p base initial l .x9 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x9 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 3 (by decide)
    exact ⟨w,(first_reg p base initial l .x18 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x18 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 4 (by decide)
    exact ⟨w,(first_reg p base initial l .x19 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x19 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 5 (by decide)
    exact ⟨w,(first_reg p base initial l .x20 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x20 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 6 (by decide)
    exact ⟨w,(first_reg p base initial l .x21 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x21 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 7 (by decide)
    exact ⟨w,(first_reg p base initial l .x22 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x22 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 8 (by decide)
    exact ⟨w,(first_reg p base initial l .x23 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x23 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 9 (by decide)
    exact ⟨w,(first_reg p base initial l .x24 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x24 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 10 (by decide)
    exact ⟨w,(first_reg p base initial l .x25 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x25 (by decide) (by decide) (by decide) 13).trans h)⟩
  · exact ⟨_,first_work _ _ _ _⟩
  · obtain ⟨w,h⟩ := o.entry.saved 12 (by decide)
    exact ⟨w,(first_reg p base initial l .x27 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x27 (by decide) (by decide) (by decide) 13).trans h)⟩

end Start
end Discv5.OnPing.RISCV64
