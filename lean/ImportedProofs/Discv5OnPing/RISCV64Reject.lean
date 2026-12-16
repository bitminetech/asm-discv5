import ImportedProofs.Discv5OnPing.RISCV64Probe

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

open PacketEncode.RISCV64 (fixedRegs)

variable {d : Table} {e : Probe} {y : Machine}
variable (f : Front p base l i r d code initial) (path : ProbedPath p base l d initial e s t y)

include f path

theorem ProbedPath.frame : CallFrame l code (ramView p (pushState p initial base 13)) (ramView p y) := by
  rw [path.state]
  exact (f.test_run path.field path.item).2.2

theorem ProbedPath.back :
    Back base l initial (statusTarget (Table.status (ramView p initial) l d)) y := by
  have h := (f.test_run path.field path.item).2.1
  rw [path.state]
  have reg (j : Register) (pc : j ≠ .PC) (np : j ≠ .nextPC) :
      (tested base (Table.status (ramView p initial) l d) t).regs.get? j = t.regs.get? j :=
    (read_put_other _ _ _ _ pc).trans (read_put_other _ _ _ _ np)
  refine ⟨read_put _ _ _,(reg .x2 (by decide) (by decide)).trans h.sp,
    (reg .x26 (by decide) (by decide)).trans h.work,?_,?_⟩
  · exact (show fixedRegs (tested base (Table.status (ramView p initial) l d) t) = fixedRegs t from Prod.ext
      (reg .x3 (by decide) (by decide)) (reg .x4 (by decide) (by decide))).trans h.fixed
  · intro j hj
    obtain ⟨v,hv⟩ := h.saved j hj
    refine ⟨v,Eq.trans ?_ hv⟩
    have h : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := by omega
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact reg .x1 (by decide) (by decide)
    · exact reg .x8 (by decide) (by decide)
    · exact reg .x9 (by decide) (by decide)
    · exact reg .x18 (by decide) (by decide)
    · exact reg .x19 (by decide) (by decide)
    · exact reg .x20 (by decide) (by decide)
    · exact reg .x21 (by decide) (by decide)
    · exact reg .x22 (by decide) (by decide)
    · exact reg .x23 (by decide) (by decide)
    · exact reg .x24 (by decide) (by decide)
    · exact reg .x25 (by decide) (by decide)
    · exact reg .x26 (by decide) (by decide)
    · exact reg .x27 (by decide) (by decide)

theorem ProbedPath.continue_call (ok : selected t ≠ 0#64) : Back base l initial 21 y := by
  have back := path.back f
  rw [← path.valid,statusTarget,if_neg ok] at back
  exact back

theorem ProbedPath.early (bad : selected t = 0#64) : Epilogue base l initial y := by
  have back := path.back f
  rw [← path.valid,statusTarget,if_pos bad] at back
  exact ⟨back.pc,back.sp,back.fixed⟩

theorem ProbedPath.drop (bad : selected t = 0#64)
    (platform : ExitPlatform p initial y base) :
    ∃ v, BodyReplay base (link initial) y (exitTrace initial base) v ∧
      v.mem = y.mem ∧ Returned initial v := by
  have o := f.origin
  have frame := path.frame f
  exact leave o (path.early f bad) (frame.saved o.space) platform

theorem ProbedPath.unchanged {v : Machine} (eq : v.mem = y.mem) :
    Reply.Stable l (ramView p initial) (ramView p v) ∧
    (∀ q, code q → (ramView p v).read8 q = (ramView p initial).read8 q) := by
  have frame : CallFrame l code (ramView p (pushState p initial base 13)) (ramView p v) :=
    (path.frame f).trans (memory_frame eq)
  exact ⟨stable f.origin.space f.origin.save frame.partial,
    frame.image f.origin.space f.origin.save⟩

end Discv5.OnPing.RISCV64
