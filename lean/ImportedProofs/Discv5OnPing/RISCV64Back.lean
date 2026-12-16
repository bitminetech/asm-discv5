import ImportedProofs.Discv5OnPing.RISCV64First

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
variable {d : Table}

structure Back (base : Address) (l : Layout) (initial : Machine) (j : SiteIndex) (s : Machine) : Prop where
  pc : s.regs.get? .PC = some (sitePC base j)
  sp : s.regs.get? .x2 = some (level l)
  work : s.regs.get? .x26 = some l.scratch.base
  fixed : fixedRegs s = fixedRegs initial
  saved : ∀ j < 13, ∃ w, savedGpr s j = some w

theorem first_fixed (p : Placement) (base : Address) (l : Layout) (initial : Machine) :
    fixedRegs (first p base initial l) = fixedRegs initial := by
  unfold fixedRegs
  apply Prod.ext
  all_goals
    dsimp only
    rw [first_reg _ _ _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    exact push_preserves p initial base _ (by decide) (by decide) (by decide) 13

theorem Start.after_field {xs} (o : Start p base l i r code initial)
    (data : Table.Incoming (ramView p initial) l d)
    (entry : Discv5.Requirements.MsgField.RISCV64.Entry (view p (first p base initial l)) (first p base initial l) d.shape)
    (run : Discv5.Requirements.MsgField.RISCV64.Completed (first p base initial l) t xs) :
    Back base l initial 17 t ∧ t.mem = (first p base initial l).mem ∧
    t.regs.get? .x10 = some (d.field l) := by
  have abi := links.field.abi (view p (first p base initial l)) (first p base initial l) d.shape t xs entry run
  have val := (o.field_args data).returned links.field entry run
  have kept := abi.2
  have ra : Discv5.Model.MsgField.RISCV64.link (first p base initial l) = sitePC base 17 := by
    rw [Discv5.Model.MsgField.RISCV64.link,first_link]; rfl
  refine ⟨⟨abi.1.trans (congrArg some ra),(kept.registers .x2 rfl).trans o.initial_regs.1,
    (kept.registers .x26 rfl).trans (first_work _ _ _ _),?_,?_⟩,kept.memory,val⟩
  · exact (show fixedRegs t = fixedRegs (first p base initial l) from
      Prod.ext (kept.registers .x3 rfl) (kept.registers .x4 rfl)).trans (first_fixed _ _ _ _)
  · intro j hj
    obtain ⟨v,hv⟩ := o.saved_present j hj
    refine ⟨v,Eq.trans ?_ hv⟩
    have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact kept.registers .x1 rfl
    · exact kept.registers .x8 rfl
    · exact kept.registers .x9 rfl
    · exact kept.registers .x18 rfl
    · exact kept.registers .x19 rfl
    · exact kept.registers .x20 rfl
    · exact kept.registers .x21 rfl
    · exact kept.registers .x22 rfl
    · exact kept.registers .x23 rfl
    · exact kept.registers .x24 rfl
    · exact kept.registers .x25 rfl
    · exact kept.registers .x26 rfl
    · exact kept.registers .x27 rfl

end Discv5.OnPing.RISCV64
