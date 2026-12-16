import ImportedProofs.Discv5OnTalkReq.RISCV64Store

noncomputable section

namespace Discv5.OnTalkReq.RISCV64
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

variable {l : Layout} {i : Input} {id : Id} {code : Address → Prop}
variable {p : Placement} {initial s t : Machine} {base : Address}

open PacketEncode.RISCV64 (fixedRegs)

structure Parameters (l : Layout) (id : Id) (dest ret : Address) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some dest
  link : Discv5.LogDistance.RISCV64.link s = ret
  sp : s.regs.get? .x2 = some (level l)
  work : s.regs.get? .x10 = some l.scratch.base
  kind : s.regs.get? .x11 = some 6
  last : s.regs.get? .x12 = some ((Reply.payload l).base + BitVec.ofNat 64 (response id).payload.length)
  linkReg : s.regs.get? .x1 = some ret
  saved : ∀ j < 13, ∃ w, savedGpr s j = some w

theorem appended_other (p : Placement) (base : Address) (l : Layout) (id : Id) (t : Machine)
    (j : Register) (pc : j ≠ .PC) (np : j ≠ .nextPC) (tmp : j ≠ .x5) :
    (appended p t base (OnTalkReq.destination l id)).regs.get? j = t.regs.get? j := by
  unfold appended putByte
  rw [read_put_other _ _ _ _ pc]
  change (put (prepared t base) .nextPC (sitePC base 18)).regs.get? j = _
  rw [read_put_other _ _ _ _ np]
  exact advance_other _ _ _ _ _ pc tmp np

theorem second_fixed (p : Placement) (base : Address) (l : Layout) (id : Id) (t : Machine) :
    fixedRegs (second p base l id t) = fixedRegs t := by
  unfold fixedRegs second replyCall called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

      | rw [appended_other _ _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem restore_saved (p : Placement) (base : Address) (l : Layout) (id : Id) (t : Machine)
    (j : Register) (pc : j ≠ .PC) (ra : j ≠ .x1) (np : j ≠ .nextPC)
    (a : j ≠ .x10) (b : j ≠ .x11) (c : j ≠ .x12) (d : j ≠ .x5) :
    (second p base l id t).regs.get? j = t.regs.get? j := by
  unfold second replyCall called
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
    advance_other _ _ _ _ _ pc b np,advance_other _ _ _ _ _ pc a np,advance_other _ _ _ _ _ pc c np,
    appended_other _ _ _ _ _ _ pc np d]

theorem saved_second (h : Back base l t) :
    ∀ j < 13, ∃ w, savedGpr (second p base l id t) j = some w := by
  intro j hj
  have set : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases set with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨sitePC base 22,?_⟩
    change (second p base l id t).regs.get? .x1 = _
    unfold second replyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · obtain ⟨w,u⟩ := h.saved 1 (by decide)
    exact ⟨w,(restore_saved p base l id t .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 2 (by decide)
    exact ⟨w,(restore_saved p base l id t .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 3 (by decide)
    exact ⟨w,(restore_saved p base l id t .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 4 (by decide)
    exact ⟨w,(restore_saved p base l id t .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 5 (by decide)
    exact ⟨w,(restore_saved p base l id t .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 6 (by decide)
    exact ⟨w,(restore_saved p base l id t .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 7 (by decide)
    exact ⟨w,(restore_saved p base l id t .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 8 (by decide)
    exact ⟨w,(restore_saved p base l id t .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 9 (by decide)
    exact ⟨w,(restore_saved p base l id t .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 10 (by decide)
    exact ⟨w,(restore_saved p base l id t .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 11 (by decide)
    exact ⟨w,(restore_saved p base l id t .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 12 (by decide)
    exact ⟨w,(restore_saved p base l id t .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩

theorem end_address (l : Layout) (id : Id) :
    OnTalkReq.destination l id + 1 = (Reply.payload l).base + BitVec.ofNat 64 (response id).payload.length := by
  rw [length,BitVec.ofNat_add,OnTalkReq.destination,ReqidOut.endPointer,BitVec.add_assoc]
  rfl

theorem parameters (h : Back base l t) :
    Parameters l id (childPC base .reply) (sitePC base 22) (second p base l id t) := by
  have ra : (second p base l id t).regs.get? .x1 = some (sitePC base 22) := by
    unfold second replyCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,ra,saved_second h⟩
  · unfold link
    rw [ra]; rfl
  · exact (restore_saved p base l id t .x2 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)).trans h.sp
  all_goals
    try rw [← end_address]
    unfold second replyCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]

end Discv5.OnTalkReq.RISCV64
