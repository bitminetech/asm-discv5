import ImportedProofs.Discv5Reply.RISCV64Start

noncomputable section

namespace Discv5.Reply.RISCV64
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
    (j : Register) (pc : j ≠ .PC) (ra : j ≠ .x1) (np : j ≠ .nextPC) (work : j ≠ .x26) :
    (first p base initial l).regs.get? j = (pushState p initial base 13).regs.get? j := by
  unfold first finishCall called
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
    advance_other _ _ _ _ _ pc work np]

theorem first_link (p : Placement) (base : Address) (initial : Machine) (l : Layout) :
    (first p base initial l).regs.get? .x1 = some (sitePC base 16) := by
  unfold first finishCall called
  rw [read_put_other _ _ _ _ (by decide),read_put]

theorem first_work (p : Placement) (base : Address) (initial : Machine) (l : Layout) :
    (first p base initial l).regs.get? .x26 = some l.scratch.base := by
  unfold first finishCall called advanceData
  repeat rw [read_put_other _ _ _ _ (by decide)]
  rw [read_put]

namespace Start
variable (o : Start p base l i r code initial)
include o

theorem initial_regs :
    (first p base initial l).regs.get? .x2 = some l.sp ∧
    (first p base initial l).regs.get? .x10 = some l.scratch.base ∧
    (first p base initial l).regs.get? .x11 = some r.kind ∧
    (first p base initial l).regs.get? .x12 = some ((payload l).base + BitVec.ofNat 64 r.payload.length) := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals rw [first_reg _ _ _ _ _ (by decide) (by decide) (by decide) (by decide)]
  · exact (setup_cursor p initial base).2.1.trans (congrArg some o.sp)
  · exact (setup_cursor p initial base).2.2.2.1.trans o.work
  · exact (setup_cursor p initial base).2.2.2.2.trans o.kind
  · exact (push_preserves p initial base .x12 (by decide) (by decide) (by decide) 13).trans o.last

theorem saved_present : ∀ j < 13, ∃ w, savedGpr (first p base initial l) j = some w := by
  intro j hj
  have set : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases set with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,first_link _ _ _ _⟩
  · obtain ⟨w,h⟩ := o.entry.saved 1 (by decide)
    exact ⟨w,(first_reg p base initial l .x8 (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x8 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 2 (by decide)
    exact ⟨w,(first_reg p base initial l .x9 (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x9 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 3 (by decide)
    exact ⟨w,(first_reg p base initial l .x18 (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x18 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 4 (by decide)
    exact ⟨w,(first_reg p base initial l .x19 (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x19 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 5 (by decide)
    exact ⟨w,(first_reg p base initial l .x20 (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x20 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 6 (by decide)
    exact ⟨w,(first_reg p base initial l .x21 (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x21 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 7 (by decide)
    exact ⟨w,(first_reg p base initial l .x22 (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x22 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 8 (by decide)
    exact ⟨w,(first_reg p base initial l .x23 (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x23 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 9 (by decide)
    exact ⟨w,(first_reg p base initial l .x24 (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x24 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 10 (by decide)
    exact ⟨w,(first_reg p base initial l .x25 (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x25 (by decide) (by decide) (by decide) 13).trans h)⟩
  · exact ⟨_,first_work _ _ _ _⟩
  · obtain ⟨w,h⟩ := o.entry.saved 12 (by decide)
    exact ⟨w,(first_reg p base initial l .x27 (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x27 (by decide) (by decide) (by decide) 13).trans h)⟩

theorem args : Args l r (first p base initial l) := by
  obtain ⟨top,work,kind,last⟩ := o.initial_regs
  refine ⟨o.arch,?_,?_,?_,?_⟩
  · unfold stackPointer
    rw [top]; rfl
  · rw [MsgFinish.RISCV64.scratch,work]; rfl
  · rw [MsgFinish.RISCV64.kind,kind]; rfl
  · rw [MsgFinish.RISCV64.length,MsgFinish.RISCV64.source,MsgFinish.RISCV64.scratch,last,work]
    change (payload l).base + BitVec.ofNat 64 r.payload.length - (payload l).base = _
    rw [BitVec.add_comm (payload l).base,BitVec.add_sub_cancel]

omit o in
theorem called_frame : CallFrame l code (ramView p (pushState p initial base 13)) (ramView p (first p base initial l)) :=
  fun _ _ _ => rfl

theorem enter (m : MsgFinish.RISCV64.ReplyMapping p (first p base initial l) (childPC base .finishMessage) code) :
    MsgFinish.RISCV64.Entry p (first p base initial l) (childPC base .finishMessage) := by
  obtain ⟨top,work,kind,last⟩ := o.initial_regs
  refine finish_entry o.args o.space m ?_ ?_ ?_ ?_ ?_ ?_ o.saved_present
  · exact read_put _ _ _
  · change _ = some (stackPointer _)
    rw [o.args.sp]; exact top
  · rw [o.args.work]; exact work
  · rw [o.args.kind]; exact kind
  · rw [o.args.src,o.args.length]; exact last
  · unfold link
    rw [first_link]; rfl

end Start
end Discv5.Reply.RISCV64
