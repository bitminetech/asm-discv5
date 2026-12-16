import ImportedProofs.Discv5Reply.RISCV64Back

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

open PacketEncode.RISCV64 (fixedRegs)

structure Parameters (l : Layout) (dest ret : Address) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some dest
  link : Discv5.LogDistance.RISCV64.link s = ret
  sp : s.regs.get? .x2 = some l.sp
  work : s.regs.get? .x10 = some l.scratch.base
  peer : s.regs.get? .x11 = some l.target.base
  ep : s.regs.get? .x12 = some l.endpoint.base
  linkReg : s.regs.get? .x1 = some ret
  saved : ∀ j < 13, ∃ w, savedGpr s j = some w

theorem second_fixed (base : Address) (l : Layout) (t : Machine) :
    fixedRegs (sendCall t base l.scratch.base) = fixedRegs t := by
  unfold fixedRegs sendCall called
  apply Prod.ext
  all_goals
    dsimp only
    repeat first
      | rw [read_put_other _ _ _ _ (by decide)]
      | rw [advance_other _ _ _ _ _ (by decide) (by decide) (by decide)]

theorem restore_saved (base : Address) (l : Layout) (t : Machine)
    (j : Register) (pc : j ≠ .PC) (ra : j ≠ .x1) (np : j ≠ .nextPC)
    (a : j ≠ .x10) (b : j ≠ .x11) (c : j ≠ .x12) :
    (sendCall t base l.scratch.base).regs.get? j = t.regs.get? j := by
  unfold sendCall called
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
    advance_other _ _ _ _ _ pc c np,advance_other _ _ _ _ _ pc b np,advance_other _ _ _ _ _ pc a np]

theorem saved_second (h : Back base l t) :
    ∀ j < 13, ∃ w, savedGpr (sendCall t base l.scratch.base) j = some w := by
  intro j hj
  have set : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases set with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨sitePC base 20,?_⟩
    change (sendCall t base l.scratch.base).regs.get? .x1 = _
    unfold sendCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · obtain ⟨w,u⟩ := h.saved 1 (by decide)
    exact ⟨w,(restore_saved base l t .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 2 (by decide)
    exact ⟨w,(restore_saved base l t .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 3 (by decide)
    exact ⟨w,(restore_saved base l t .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 4 (by decide)
    exact ⟨w,(restore_saved base l t .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 5 (by decide)
    exact ⟨w,(restore_saved base l t .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 6 (by decide)
    exact ⟨w,(restore_saved base l t .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 7 (by decide)
    exact ⟨w,(restore_saved base l t .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 8 (by decide)
    exact ⟨w,(restore_saved base l t .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 9 (by decide)
    exact ⟨w,(restore_saved base l t .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 10 (by decide)
    exact ⟨w,(restore_saved base l t .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 11 (by decide)
    exact ⟨w,(restore_saved base l t .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 12 (by decide)
    exact ⟨w,(restore_saved base l t .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩

theorem parameters (reply : l.origin = .reply) (h : Back base l t) :
    Parameters l (childPC base .send) (sitePC base 20) (sendCall t base l.scratch.base) := by
  have peer : l.target.base = l.scratch.base + 176 := by
    rw [Layout.target,reply]; rfl
  have ep : l.endpoint.base = l.scratch.base + 32 := by
    rw [Layout.endpoint,reply]; rfl
  have ra : (sendCall t base l.scratch.base).regs.get? .x1 = some (sitePC base 20) := by
    unfold sendCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,ra,saved_second h⟩
  · unfold link
    rw [ra]; rfl
  · exact (restore_saved base l t .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp
  all_goals
    try rw [peer]
    try rw [ep]
    unfold sendCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]

theorem second_run (h : Back base l t)
    (region : ∀ u, Kept t u → u.mem = t.mem → Ready p u base (link initial))
    (aligned : Sail.BitVec.access (childPC base .send) 0 = 0#1) :
    BodyReplay base (link initial) t (sendEvents base) (sendCall t base l.scratch.base) := by
  exact (send_call region h.pc h.work aligned).1

theorem Start.retains {xs} (o : Start p base l i r code initial) (entry : MsgFinish.RISCV64.Entry p (first p base initial l) (childPC base .finishMessage))
    (run : MsgFinish.RISCV64.Completed (childPC base .finishMessage) (first p base initial l) t xs) : Retained l code i (ramView p initial) (ramView p (pushState p initial base 13)) (ramView p (sendCall t base l.scratch.base)) := by
  have call := (Start.called_frame (code := code) (l := l) (initial := initial) (p := p) (base := base))
  have input := payload_kept o.space o.save call o.fields
  have data := encoded o.args o.space input entry run
  have frame := finish_effect o.args o.space o.distinct entry run
  refine retained o.space o.save call frame ?_ data
  exact fun _ _ _ => rfl

end Discv5.Reply.RISCV64
