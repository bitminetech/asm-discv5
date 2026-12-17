import ImportedProofs.Discv5RequestDispatch.Buffer
import Proofs.Discv5RequestsResendRISCV64Deadline
import ImportedProofs.Discv5RequestDispatch.RISCV64Sent

noncomputable section

namespace Discv5.RequestsResend.RISCV64
open RequestDispatch
open RequestDispatch.RISCV64
open SendMessage (Layout Input Word)
open LeanRV64D LeanRV64D.Functions
open Discv5.Bucket.RISCV64 (Placement view)
open Discv5.LogDistance.RISCV64 (Machine)
open Discv5.PacketEncode.RISCV64 (ramView view_word)
open Discv5.RISCV64.LinuxRAM
open Discv5.Bucket.RISCV64 (savedGpr advanceData)
open Discv5.LogDistance.RISCV64 (link)
open Discv5.Baseline
open PacketEncode.RISCV64 (fixedRegs)

set_option maxRecDepth 28000
set_option maxHeartbeats 2200000

variable {s t : Machine} {l : Layout} {i : Input} {q : Word}
variable {p : Placement} {base : Address}
variable {code : Address → Prop} {j : Fin 32} {w : Wire}

structure Holding (l : Layout) (j : Fin 32) (s : Machine) : Prop where
  arch : l.isa = .riscv64
  sp : s.regs.get? .x2 = some l.sp
  work : s.regs.get? .x26 = some l.scratch.base
  slot : s.regs.get? .x18 = some (record l j.val).base
  scratchAligned : l.scratch.base.toNat % 8 = 0
  stateAligned : l.state.toNat % 8 = 0
  saved : ∀ i < 13, ∃ v, savedGpr s i = some v

theorem keep_message (base : Address) (l : Layout) (idx : Fin 32) (t : Machine)
    (j : Register) (pc : j ≠ .PC) (ra : j ≠ .x1) (np : j ≠ .nextPC)
    (a : j ≠ .x10) (b : j ≠ .x11) (_c : j ≠ .x12) :
    (messageCall t base l.scratch.base (record l idx.val).base).regs.get? j = t.regs.get? j := by
  unfold messageCall called
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
    advance_other _ _ _ _ _ pc b np,advance_other _ _ _ _ _ pc a np]

theorem saved_message (base : Address) {idx : Fin 32} (h : Holding l idx t) :
    ∀ j < 13, ∃ w, savedGpr (messageCall t base l.scratch.base (record l idx.val).base) j = some w := by
  intro j hj
  have set : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases set with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨sitePC base 38,?_⟩
    change (messageCall t base l.scratch.base (record l idx.val).base).regs.get? .x1 = _
    unfold messageCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · obtain ⟨w,u⟩ := h.saved 1 (by decide)
    exact ⟨w,(keep_message base l idx t .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 2 (by decide)
    exact ⟨w,(keep_message base l idx t .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 3 (by decide)
    exact ⟨w,(keep_message base l idx t .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 4 (by decide)
    exact ⟨w,(keep_message base l idx t .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 5 (by decide)
    exact ⟨w,(keep_message base l idx t .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 6 (by decide)
    exact ⟨w,(keep_message base l idx t .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 7 (by decide)
    exact ⟨w,(keep_message base l idx t .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 8 (by decide)
    exact ⟨w,(keep_message base l idx t .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 9 (by decide)
    exact ⟨w,(keep_message base l idx t .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 10 (by decide)
    exact ⟨w,(keep_message base l idx t .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 11 (by decide)
    exact ⟨w,(keep_message base l idx t .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 12 (by decide)
    exact ⟨w,(keep_message base l idx t .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩

theorem keep_send (base : Address) (l : Layout) (idx : Fin 32) (t : Machine)
    (j : Register) (pc : j ≠ .PC) (ra : j ≠ .x1) (np : j ≠ .nextPC)
    (a : j ≠ .x10) (b : j ≠ .x11) (c : j ≠ .x12) :
    (sendCall t base l.scratch.base (record l idx.val).base).regs.get? j = t.regs.get? j := by
  unfold sendCall called
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
    advance_other _ _ _ _ _ pc c np,advance_other _ _ _ _ _ pc b np,advance_other _ _ _ _ _ pc a np]

theorem saved_send (base : Address) {idx : Fin 32} (h : Holding l idx t) :
    ∀ j < 13, ∃ w, savedGpr (sendCall t base l.scratch.base (record l idx.val).base) j = some w := by
  intro j hj
  have set : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases set with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨sitePC base 42,?_⟩
    change (sendCall t base l.scratch.base (record l idx.val).base).regs.get? .x1 = _
    unfold sendCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  · obtain ⟨w,u⟩ := h.saved 1 (by decide)
    exact ⟨w,(keep_send base l idx t .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 2 (by decide)
    exact ⟨w,(keep_send base l idx t .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 3 (by decide)
    exact ⟨w,(keep_send base l idx t .x18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 4 (by decide)
    exact ⟨w,(keep_send base l idx t .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 5 (by decide)
    exact ⟨w,(keep_send base l idx t .x20 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 6 (by decide)
    exact ⟨w,(keep_send base l idx t .x21 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 7 (by decide)
    exact ⟨w,(keep_send base l idx t .x22 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 8 (by decide)
    exact ⟨w,(keep_send base l idx t .x23 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 9 (by decide)
    exact ⟨w,(keep_send base l idx t .x24 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 10 (by decide)
    exact ⟨w,(keep_send base l idx t .x25 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 11 (by decide)
    exact ⟨w,(keep_send base l idx t .x26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩
  · obtain ⟨w,u⟩ := h.saved 12 (by decide)
    exact ⟨w,(keep_send base l idx t .x27 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans u⟩

theorem message_frame (p : Placement) (base : Address) (_g : Space l i code) (_h : Holding l j s) :
    Reply.CallFrame l code (ramView p s) (ramView p (messageCall s base l.scratch.base (record l j.val).base)) :=
  fun _ _ _ => rfl

theorem send_frame (p : Placement) (base : Address) (_g : Space l i code) (_h : Holding l j s) :
    Reply.CallFrame l code (ramView p s) (ramView p (sendCall s base l.scratch.base (record l j.val).base)) :=
  fun _ _ _ => rfl

theorem message_args (p : Placement) (base : Address) (h : Holding l j s)
    (b : Buffer l i j w (ramView p (messageCall s base l.scratch.base (record l j.val).base))) :
    MessageArgs l j p (childPC base .message) (messageCall s base l.scratch.base (record l j.val).base) := by
  have top : (messageCall s base l.scratch.base (record l j.val).base).regs.get? .x2 = some l.sp :=
    (keep_message base l j s .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp
  have ra : (messageCall s base l.scratch.base (record l j.val).base).regs.get? .x1 = some (sitePC base 38) := by
    unfold messageCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  have wreg : (messageCall s base l.scratch.base (record l j.val).base).regs.get? .x10 = some l.scratch.base := by
    unfold messageCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have qreg : (messageCall s base l.scratch.base (record l j.val).base).regs.get? .x11 = some (record l j.val).base := by
    unfold messageCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]
  have work : RequestMessage.RISCV64.scratch (messageCall s base l.scratch.base (record l j.val).base) = l.scratch.base := by rw [RequestMessage.RISCV64.scratch,wreg]; rfl
  have slot : RequestMessage.RISCV64.request (messageCall s base l.scratch.base (record l j.val).base) = (record l j.val).base := by rw [RequestMessage.RISCV64.request,qreg]; rfl
  have input := message_data b.core work slot (fun _ => b.fit)
  have sp : RequestMessage.RISCV64.stackPointer (messageCall s base l.scratch.base (record l j.val).base) = l.sp := by rw [RequestMessage.RISCV64.stackPointer,top]; rfl
  refine ⟨h.arch,sp,work,slot,read_put _ _ _,?_,?_,?_,h.scratchAligned,h.stateAligned,?_,
    saved_message base h,input.1,input.2⟩
  · rw [sp]; exact top
  · rw [work]; exact wreg
  · rw [slot]; exact qreg
  · rw [link,ra]; rfl

theorem send_args (base : Address) (h : Holding l j s) (origin : l.origin = .request j) :
    Reply.RISCV64.Parameters l (childPC base .send) (sitePC base 42) (sendCall s base l.scratch.base (record l j.val).base) := by
  have peer := record_target origin
  have ep := record_endpoint origin
  have ra : (sendCall s base l.scratch.base (record l j.val).base).regs.get? .x1 = some (sitePC base 42) := by
    unfold sendCall called
    rw [read_put_other _ _ _ _ (by decide),read_put]
  refine ⟨read_put _ _ _,?_,?_,?_,?_,?_,ra,saved_send base h⟩
  · unfold link
    rw [ra]; rfl
  · exact (keep_send base l j s .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp
  all_goals
    try rw [peer]
    try rw [ep]
    unfold sendCall called advanceData
    repeat rw [read_put_other _ _ _ _ (by decide)]
    rw [read_put]

end Discv5.RequestsResend.RISCV64
