import ImportedProofs.Discv5NodesSend.RISCV64Writer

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

open PacketEncode.RISCV64 (fixedRegs)

theorem protected_regs {xs} (entry : ReqidOut.RISCV64.Entry p s (childPC base .identifier))
    (run : ReqidOut.RISCV64.Completed (childPC base .identifier) s t xs) : fixedRegs t = fixedRegs s := by
  have kept := (links.finish.abi p s (childPC base .identifier) t xs entry run).2.2.2
  exact Prod.ext (kept.registers .x3 (by decide)) (kept.registers .x4 (by decide))

theorem first_reg (p : Placement) (base : Address) (initial : Machine) (l : Layout) (r : Request)
    (j : Register) (pc : j ≠ .PC) (ra : j ≠ .x1) (np : j ≠ .nextPC) (work : j ≠ .x26) (lo : j ≠ .x9)
    (hi : j ≠ .x18) (total : j ≠ .x19) (size : j ≠ .x20) :
    (first p base initial l r).regs.get? j = (pushState p initial base 13).regs.get? j := by
  unfold first identifierCall called
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
    advance_other _ _ _ _ _ pc size np,advance_other _ _ _ _ _ pc total np,
    advance_other _ _ _ _ _ pc hi np,advance_other _ _ _ _ _ pc lo np,advance_other _ _ _ _ _ pc work np]

theorem first_link (p : Placement) (base : Address) (initial : Machine) (l : Layout) (r : Request) :
    (first p base initial l r).regs.get? .x1 = some (sitePC base 20) := by
  unfold first identifierCall called
  rw [read_put_other _ _ _ _ (by decide),read_put]

theorem first_work (p : Placement) (base : Address) (initial : Machine) (l : Layout) (r : Request) :
    (first p base initial l r).regs.get? .x26 = some l.scratch.base := by
  unfold first identifierCall called advanceData
  repeat rw [read_put_other _ _ _ _ (by decide)]
  rw [read_put]

theorem first_lo (p : Placement) (base : Address) (initial : Machine) (l : Layout) (r : Request) :
    (first p base initial l r).regs.get? .x9 = some r.lo := by
  unfold first identifierCall called advanceData
  repeat rw [read_put_other _ _ _ _ (by decide)]
  rw [read_put]

theorem first_hi (p : Placement) (base : Address) (initial : Machine) (l : Layout) (r : Request) :
    (first p base initial l r).regs.get? .x18 = some r.hi := by
  unfold first identifierCall called advanceData
  repeat rw [read_put_other _ _ _ _ (by decide)]
  rw [read_put]

theorem first_total (p : Placement) (base : Address) (initial : Machine) (l : Layout) (r : Request) :
    (first p base initial l r).regs.get? .x19 = some r.total := by
  unfold first identifierCall called advanceData
  repeat rw [read_put_other _ _ _ _ (by decide)]
  rw [read_put]

theorem first_size (p : Placement) (base : Address) (initial : Machine) (l : Layout) (r : Request) :
    (first p base initial l r).regs.get? .x20 = some r.size := by
  unfold first identifierCall called advanceData
  repeat rw [read_put_other _ _ _ _ (by decide)]
  rw [read_put]

namespace Start
variable (o : Start p base l i r code initial)
include o

theorem initial_regs :
    (first p base initial l r).regs.get? .x2 = some (level l) ∧
    (first p base initial l r).regs.get? .x10 = some l.scratch.base := by
  constructor
  all_goals rw [first_reg _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · exact (setup_cursor p initial base).2.1.trans (congrArg some o.sp)
  · exact (setup_cursor p initial base).2.2.2.1.trans o.work

theorem saved_present : ∀ j < 13, ∃ w, savedGpr (first p base initial l r) j = some w := by
  intro j hj
  have set : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases set with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨_,first_link _ _ _ _ _⟩
  · obtain ⟨w,h⟩ := o.entry.saved 1 (by decide)
    exact ⟨w,(first_reg p base initial l r .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x8 (by decide) (by decide) (by decide) 13).trans h)⟩
  · exact ⟨_,first_lo _ _ _ _ _⟩
  · exact ⟨_,first_hi _ _ _ _ _⟩
  · exact ⟨_,first_total _ _ _ _ _⟩
  · exact ⟨_,first_size _ _ _ _ _⟩
  · obtain ⟨w,h⟩ := o.entry.saved 6 (by decide)
    exact ⟨w,(first_reg p base initial l r .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x21 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 7 (by decide)
    exact ⟨w,(first_reg p base initial l r .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x22 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 8 (by decide)
    exact ⟨w,(first_reg p base initial l r .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x23 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 9 (by decide)
    exact ⟨w,(first_reg p base initial l r .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x24 (by decide) (by decide) (by decide) 13).trans h)⟩
  · obtain ⟨w,h⟩ := o.entry.saved 10 (by decide)
    exact ⟨w,(first_reg p base initial l r .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x25 (by decide) (by decide) (by decide) 13).trans h)⟩
  · exact ⟨_,first_work _ _ _ _ _⟩
  · obtain ⟨w,h⟩ := o.entry.saved 12 (by decide)
    exact ⟨w,(first_reg p base initial l r .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
      ((push_preserves p initial base .x27 (by decide) (by decide) (by decide) 13).trans h)⟩

theorem id_args : Args p l r (first p base initial l r) := by
  have same := parsed_kept o.space o.save (called_frame (l := l) (code := code) (initial := initial) (p := p) (base := base) (r := r)) o.parsed
  obtain ⟨top,work⟩ := o.initial_regs
  refine ⟨o.arch,?_,?_,same⟩
  · unfold stackPointer; rw [top]; rfl
  · rw [ReqidOut.RISCV64.scratch,work]; rfl

theorem id_entry (m : ReqidOut.RISCV64.TalkMapping p (first p base initial l r) (childPC base .identifier) code) :
    ReqidOut.RISCV64.Entry p (first p base initial l r) (childPC base .identifier) := by
  obtain ⟨top,work⟩ := o.initial_regs
  refine finish_entry o.id_args o.space m (read_put _ _ _) ?_ ?_ ?_ o.saved_present
  · change _ = some (stackPointer _)
    rw [o.id_args.sp]; exact top
  · rw [o.id_args.work]; exact work
  · unfold link; rw [first_link]; rfl

theorem id_done {xs} (entry : ReqidOut.RISCV64.Entry p (first p base initial l r) (childPC base .identifier))
    (run : ReqidOut.RISCV64.Completed (childPC base .identifier) (first p base initial l r) t xs) :
    Writing p base l r code initial 20 r.idBytes t := by
  have abi := links.finish.abi p (first p base initial l r) (childPC base .identifier) t xs entry run
  have out := finish_bytes o.id_args entry run
  have same := (called_frame (l := l) (code := code) (initial := initial) (p := p) (base := base) (r := r)).partial.trans (finish_effect o.id_args o.space o.distinct entry run)
  have fixed : fixedRegs (first p base initial l r) = fixedRegs initial := by
    unfold fixedRegs
    apply Prod.ext
    all_goals
      dsimp only
      rw [first_reg _ _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      exact push_preserves p initial base _ (by decide) (by decide) (by decide) 13
  have ra : link (first p base initial l r) = sitePC base 20 := by
    unfold link
    rw [first_link]; rfl
  refine ⟨abi.1.trans (congrArg some ra),abi.2.1.trans o.initial_regs.1,
    (abi.2.2.1 11 (by decide)).trans (first_work _ _ _ _ _),
    (abi.2.2.1 2 (by decide)).trans (first_lo _ _ _ _ _),
    (abi.2.2.1 3 (by decide)).trans (first_hi _ _ _ _ _),
    (abi.2.2.1 4 (by decide)).trans (first_total _ _ _ _ _),
    (abi.2.2.1 5 (by decide)).trans (first_size _ _ _ _ _),
    (protected_regs entry run).trans fixed,out.1,same,out.2,?_⟩
  intro j hj _
  rw [abi.2.2.1 j hj]
  exact o.saved_present j hj

end Start
end Discv5.NodesSend.RISCV64
