import Proofs.Discv5NodeRemoveARM64Round
import Proofs.Discv5NodeRemove
import Proofs.Discv5NodeCountARM64Run

namespace Discv5.Model.NodeRemove.ARM64
set_option maxRecDepth 4000
open Arm64 Discv5.Baseline
open Discv5.Reference.NodeCount (Slot slots slotSize slotAddress resultAddress)
open Discv5.Reference.NodeRemove (scan scan_index scan_succ)
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)
open Discv5.Model.NodeCount.ARM64 (slot_advance remaining_sub remaining_last)

def nextSite (i : Nat) : Fin 32 := if i + 1 = slots then 24 else 9

theorem advanceRound {base table : Address} {bucket : BitVec 8} {i : Nat} {best : Option Nat} {s : State}
    (start : Cursor base 21 s) (regs : RoundRegs s table bucket i best) (inside : i < slots) :
    ∃ t, FramedReplay base s (noAccess base [21, 22, 23]) t ∧
      Cursor base (nextSite i) t ∧ t.mem = s.mem ∧ RoundRegs t table bucket (i + 1) best := by
  have h21 := site21 start
  let a := writeAt s 10 (s.readReg64 (.gpr 10) + 448#64) (sitePC base 22)
  have aStart : Cursor base 22 a := h21.2
  have ha : a.readReg64 (.gpr 11) = BitVec.ofNat 64 (slots - i) :=
    (write_other s 10 11 _ _ (by decide)).trans regs.remaining
  have h22 := site22 aStart
  let f := compareFlags (a.readReg64 (.gpr 11)) 1
  let b := (writeAt a 11 (a.readReg64 (.gpr 11) - 1#64) (sitePC base 23)).setPState f
  have hb : b.pstate.z = decide (i + 1 = slots) := by
    change f.z = _
    rw [show f.z = decide (a.readReg64 (.gpr 11) = 1#64) from compare_zero _ _, ha]
    simp only [remaining_last i inside]
  have bStart : Cursor base 23 b := h22.2
  have h23 := site23 bStart
  have target : (if !b.pstate.z then (9 : Fin 32) else 24) = nextSite i := by
    rw [hb]
    by_cases endRound : i + 1 = slots
    · simp [nextSite, endRound]
    · simp [nextSite, endRound]
  simp only [target] at h23
  refine ⟨_, h21.1.trans (h22.1.trans h23.1), h23.2, ?_, ?_⟩
  · exact (write_mem a 11 (a.readReg64 (.gpr 11) - 1#64) (sitePC base 23)).trans (write_mem s 10 _ _)
  · constructor <;>
      simp [b, a, pc_read, flags_read, write_read] <;>
      first | exact regs.selected | exact regs.bucketReg |
        exact (congrArg ((· + 448#64) : Address → Address) regs.index).trans (slot_advance table i) |
        exact (congrArg ((· - 1#64) : Address → Address) regs.remaining).trans (remaining_sub i inside)

structure TableLease (memory : Memory) (table : Address) : Prop where
  marker : ∀ i < slots, memory.canRead (slotAddress table i + 104#64) 1 = true
  bucket : ∀ i < slots, memory.canRead (slotAddress table i + 105#64) 1 = true
  added : ∀ i < slots, memory.canRead (slotAddress table i + 120#64) 8 = true
  nonzero : ∀ i < slots, slotAddress table i ≠ 0#64

def roundTrace (base table : Address) (data : Nat → Slot) (bucket : BitVec 8) (i : Nat) :=
  scanBodyTrace base table data bucket i (scan data bucket i) ++ noAccess base [21, 22, 23]

def scanTrace (base table : Address) (data : Nat → Slot) (bucket : BitVec 8) (i fuel : Nat) :
    List Observation :=
  match fuel with
  | 0 => []
  | fuel + 1 => roundTrace base table data bucket i ++
      scanTrace base table data bucket (i + 1) fuel

theorem scan_to_end {base table : Address} {bucket : BitVec 8} {memory : Memory} {s : State}
    (i fuel : Nat) (sum : i + fuel = slots)
    (start : Cursor base (if fuel = 0 then 24 else 9) s) (mem : s.mem = memory)
    (lease : TableLease memory table)
    (regs : RoundRegs s table bucket i (scan (slotAt memory table) bucket i)) :
    ∃ t, FramedReplay base s (scanTrace base table (slotAt memory table) bucket i fuel) t ∧
      Cursor base 24 t ∧ t.mem = memory ∧
      RoundRegs t table bucket slots (scan (slotAt memory table) bucket slots) := by
  induction fuel generalizing i s with
  | zero =>
    have final : i = slots := by omega
    subst i
    exact ⟨s, .done s, start, mem, regs⟩
  | succ fuel ih =>
    have inside : i < slots := by omega
    have cursor : Cursor base 9 s := start
    have body := scan_body cursor regs
      (mem.symm ▸ lease.marker i inside) (mem.symm ▸ lease.bucket i inside)
      (mem.symm ▸ lease.added i inside)
      (fun old older => mem.symm ▸ lease.added old (Nat.lt_trans (scan_index older) inside))
      (fun old older => lease.nonzero old (Nat.lt_trans (scan_index older) inside))
    obtain ⟨mid, bodyReplay, midCursor, midMem, midRegs⟩ := body
    simp only [mem] at bodyReplay midRegs
    obtain ⟨next, advance, nextCursor, nextMem, nextRegs⟩ := advanceRound midCursor midRegs inside
    have cursorNext : Cursor base (if fuel = 0 then 24 else 9) next := by
      have same : (i + 1 = slots) ↔ fuel = 0 := by omega
      simpa only [nextSite, same] using nextCursor
    rw [← scan_succ] at nextRegs
    obtain ⟨final, rest, finalCursor, finalMem, finalRegs⟩ :=
      ih (i + 1) (by omega) cursorNext (nextMem.trans (midMem.trans mem)) nextRegs
    exact ⟨final, (bodyReplay.trans advance).trans rest, finalCursor, finalMem, finalRegs⟩

end Discv5.Model.NodeRemove.ARM64
