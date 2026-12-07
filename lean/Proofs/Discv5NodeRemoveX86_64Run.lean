import Proofs.Discv5NodeRemoveX86_64Round
import Proofs.Discv5NodeCountARM64Run

namespace Discv5.Model.NodeRemove.X86_64
open X86 Discv5.Baseline
open Discv5.Reference.NodeCount (Slot slotSize slots slotAddress resultAddress)
open Discv5.Reference.NodeRemove (scan scan_succ scan_index)
open Discv5.Model.NodeCount.ARM64 (slot_advance remaining_sub remaining_last)

set_option maxRecDepth 5000

def nextSite (i : Nat) : Fin 31 := if i + 1 = slots then 23 else 9

theorem advanceRound {base table : Address} {bucket : BitVec 8} {i : Nat}
    {best : Option Nat} {s : Cpu}
    (start : Cursor base 20 s) (regs : RoundRegs s table bucket i best) (inside : i < slots)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true) :
    ∃ t, FramedReplay base s (noAccess base [20, 21, 22]) t ∧
      Cursor base (nextSite i) t ∧ t.mem = s.mem ∧ RoundRegs t table bucket (i + 1) best := by
  let a := retire 20 s
  have ea := site20 s start.live
  have p20 := start.readOrCompute (next := 21) (width := 7) ea rfl (expected := none) rfl
  let b := retire 21 a
  have eb := site21 a p20.2.live
  have p21 := p20.2.readOrCompute (next := 22) (width := 3) eb rfl (expected := none) rfl
  have flag : b.flags.zf = decide (i + 1 = slots) := by
    rw [site21_zf a p20.2.live, ea.registers]
    change decide (s.regs.r9 = 1#64) = _
    rw [regs.remaining]
    exact Bool.eq_iff_iff.mpr (by simpa only [decide_eq_true_eq] using remaining_last i inside)
  let t := retire 22 b
  have p22 := branch22 p21.2 canonicalSites
  have chosen : (if Cc.ne.eval b.flags then (9 : Fin 31) else 23) = nextSite i := by
    simp only [Cc.eval, flag]
    by_cases last : i + 1 = slots <;> simp [nextSite, last]
  have next : Cursor base (nextSite i) t := chosen ▸ p22.2.1
  refine ⟨t, p20.1.trans (p21.1.trans p22.1), next,
    p22.2.2.2.trans (eb.memory.trans ea.memory), ?_⟩
  constructor <;> rw [p22.2.2.1, eb.registers, ea.registers]
  · exact (congrArg ((· + 448#64) : Address → Address) regs.index).trans (slot_advance table i)
  · exact (congrArg ((· - 1#64) : Address → Address) regs.remaining).trans (remaining_sub i inside)
  · exact regs.selected
  · exact regs.label

def roundTrace (base table : Address) (data : Nat → Slot) (bucket : BitVec 8) (i : Nat) :=
  bodyTrace base table data bucket i (scan data bucket i) ++ noAccess base [20, 21, 22]

def scanTrace (base table : Address) (data : Nat → Slot) (bucket : BitVec 8) (i fuel : Nat) :
    List Observation :=
  match fuel with
  | 0 => []
  | fuel + 1 => roundTrace base table data bucket i ++
      scanTrace base table data bucket (i + 1) fuel

theorem scan_to_end {base table : Address} {bucket : BitVec 8} {memory : Mem} {s : Cpu}
    (i fuel : Nat) (sum : i + fuel = slots)
    (start : Cursor base (if fuel = 0 then 23 else 9) s) (memoryEq : s.mem = memory)
    (canonicalSites : ∀ site : Fin 31, canonical (sitePC base site) = true)
    (nonzero : ∀ j < slots, slotAddress table j ≠ 0#64)
    (regs : RoundRegs s table bucket i (scan (slotAt memory table) bucket i)) :
    ∃ t, FramedReplay base s (scanTrace base table (slotAt memory table) bucket i fuel) t ∧
      Cursor base 23 t ∧ t.mem = memory ∧
      RoundRegs t table bucket slots (scan (slotAt memory table) bucket slots) := by
  induction fuel generalizing i s with
  | zero =>
    have final : i = slots := by omega
    subst i
    exact ⟨s, .done s, start, memoryEq, regs⟩
  | succ fuel ih =>
    have inside : i < slots := by omega
    have cursor : Cursor base 9 s := start
    obtain ⟨mid, bodyRun, midCursor, midMem, midRegs⟩ := scanBody cursor regs canonicalSites
      (fun old choice => nonzero old (Nat.lt_trans (scan_index choice) inside))
    simp only [memoryEq] at bodyRun midRegs
    obtain ⟨next, advance, nextCursor, nextMem, nextRegs⟩ :=
      advanceRound midCursor midRegs inside canonicalSites
    have cursorNext : Cursor base (if fuel = 0 then 23 else 9) next := by
      have same : (i + 1 = slots) ↔ fuel = 0 := by omega
      simpa only [nextSite, same] using nextCursor
    rw [← scan_succ] at nextRegs
    obtain ⟨final, rest, finalCursor, finalMem, finalRegs⟩ :=
      ih (i + 1) (by omega) cursorNext (nextMem.trans (midMem.trans memoryEq)) nextRegs
    exact ⟨final, (bodyRun.trans advance).trans rest, finalCursor, finalMem, finalRegs⟩

end Discv5.Model.NodeRemove.X86_64
