import ImportedProofs.Discv5OnPing.RISCV64Writer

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

open Discv5.PacketEncode.RISCV64 (fixedRegs)

theorem id_other (s : Machine) (base work : Address) (j : Register)
    (pc : j ≠ .PC) (ra : j ≠ .x1) (np : j ≠ .nextPC) (a0 : j ≠ .x10) (ep : j ≠ .x18) :
    (identifierCall s base work).regs.get? j = s.regs.get? j := by
  unfold identifierCall called
  rw [read_put_other _ _ _ _ pc,read_put_other _ _ _ _ ra,read_put_other _ _ _ _ np,
    advance_other _ _ _ _ _ pc a0 np,advance_other _ _ _ _ _ pc ep np]

theorem id_link (s : Machine) (base work : Address) :
    (identifierCall s base work).regs.get? .x1 = some (sitePC base 24) := by
  unfold identifierCall called
  rw [read_put_other _ _ _ _ (by decide),read_put]

theorem id_work (s : Machine) (base work : Address) :
    (identifierCall s base work).regs.get? .x10 = some work := by
  unfold identifierCall called advanceData
  repeat rw [read_put_other _ _ _ _ (by decide)]
  rw [read_put]

theorem id_endpoint (s : Machine) (base work : Address) :
    (identifierCall s base work).regs.get? .x18 = some (work+32) := by
  unfold identifierCall called advanceData
  repeat rw [read_put_other _ _ _ _ (by decide)]
  rw [read_put]

theorem id_saved (h : Back base l initial 21 s) :
    ∀ j < 13, ∃ w, savedGpr (identifierCall s base l.scratch.base) j = some w := by
  intro j hj
  by_cases zero : j = 0
  · subst j; exact ⟨_,id_link _ _ _⟩
  by_cases ep : j = 3
  · subst j; exact ⟨_,id_endpoint _ _ _⟩
  obtain ⟨v,hv⟩ := h.saved j hj
  refine ⟨v,Eq.trans ?_ hv⟩
  have h : j = 1 ∨ j = 2 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact id_other _ _ _ .x8 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact id_other _ _ _ .x9 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact id_other _ _ _ .x19 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact id_other _ _ _ .x20 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact id_other _ _ _ .x21 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact id_other _ _ _ .x22 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact id_other _ _ _ .x23 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact id_other _ _ _ .x24 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact id_other _ _ _ .x25 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact id_other _ _ _ .x26 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact id_other _ _ _ .x27 (by decide) (by decide) (by decide) (by decide) (by decide)

variable (o : Start p base l i r code initial) (back : Back base l initial 21 s)
    (frame : CallFrame l code (ramView p (pushState p initial base 13)) (ramView p s))
include o back frame

theorem prepare_id (mapping : ReqidOut.RISCV64.TalkMapping p (identifierCall s base l.scratch.base) (childPC base .identifier) code)
    (platform : ∀ u, Kept s u → u.mem = s.mem → Ready p u base (link initial)) :
    BodyReplay base (link initial) s (identifierEvents base) (identifierCall s base l.scratch.base) ∧
    Args p l r (identifierCall s base l.scratch.base) ∧ ReqidOut.RISCV64.Entry p (identifierCall s base l.scratch.base) (childPC base .identifier) ∧
    CallFrame l code (ramView p (pushState p initial base 13)) (ramView p (identifierCall s base l.scratch.base)) := by
  have same : CallFrame l code (ramView p (pushState p initial base 13)) (ramView p (identifierCall s base l.scratch.base)) := frame
  have parsed := parsed_kept o.space o.save same o.parsed
  have top := (id_other s base l.scratch.base .x2 (by decide) (by decide) (by decide)
    (by decide) (by decide)).trans back.sp
  have args : Args p l r (identifierCall s base l.scratch.base) := by
    refine ⟨o.arch,?_,?_,parsed⟩
    · unfold stackPointer; rw [top]; rfl
    · rw [ReqidOut.RISCV64.scratch,id_work]; rfl
  refine ⟨(identifier_call platform back.pc back.work (o.aligned .identifier)).1,args,
    finish_entry args o.space mapping (read_put _ _ _) ?_ ?_ ?_ (id_saved back),same⟩
  · change _ = some (stackPointer _)
    rw [args.sp]; exact top
  · rw [args.work]; exact id_work _ _ _
  · unfold link; rw [id_link]; rfl

end Discv5.OnPing.RISCV64
