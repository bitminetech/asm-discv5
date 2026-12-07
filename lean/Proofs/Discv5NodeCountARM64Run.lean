import Proofs.Discv5NodeCountARM64Round

namespace Discv5.Model.NodeCount.ARM64

set_option maxRecDepth 4000
open Arm64 Discv5.Baseline Discv5.Reference.NodeCount
open Discv5.Model.Closer.ARM64 (compareFlags compare_zero)

def bucketInput (s : State) : Address := s.readReg64 (.gpr 1)
def kindInput (s : State) : Address := s.readReg64 (.gpr 2)
def scratchRead (s : State) : Address := s.readReg64 (.gpr 0) + 8

def startTrace (s : State) : List Observation :=
  (sitePC s.pc 0, some (scratchRead s, 8)) :: noReads s.pc [1, 2, 3, 4, 5]

theorem prologue {s : State} (start : Cursor s.pc 0 s)
    (permission : s.mem.canRead (scratchRead s) 8 = true) :
    ∃ t, FramedReplay s.pc s (startTrace s) t ∧ Cursor s.pc 6 t ∧
      RoundRegs t (tableBase s) (bucketInput s) (kindInput s) 0 {} := by
  have h0 := site0 start permission
  have h1 := site1 h0.2
  have h2 := site2 h1.2
  have h3 := site3 h2.2
  have h4 := site4 h3.2
  have h5 := site5 h4.2
  refine ⟨_, h0.1.trans (h1.1.trans (h2.1.trans (h3.1.trans (h4.1.trans h5.1)))), h5.2, ?_⟩
  constructor <;>
    simp [write_read, slotAddress, slotSize, slots, bucketInput, kindInput, tableBase, statePointerOffset,
      tableOffset, resultAddress]

theorem slot_advance (table : Address) (i : Nat) :
    slotAddress table i + 448#64 = slotAddress table (i + 1) := by
  unfold slotAddress slotSize
  rw [BitVec.add_assoc]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem remaining_sub (i : Nat) (inside : i < slots) :
    BitVec.ofNat 64 (slots - i) - 1#64 = BitVec.ofNat 64 (slots - (i + 1)) := by
  apply BitVec.eq_of_toNat_eq
  unfold slots at *
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  omega

theorem remaining_last (i : Nat) (inside : i < slots) :
    BitVec.ofNat 64 (slots - i) = 1#64 ↔ i + 1 = slots := by
  unfold slots at *
  constructor
  · intro eq
    have reduced := congrArg BitVec.toNat eq
    simp only [BitVec.toNat_ofNat] at reduced
    omega
  · intro last
    have a : 442 - i = 1 := by omega
    rw [a]

def nextSite (i : Nat) : Fin 29 := if i + 1 = slots then 26 else 6

theorem advanceRound {base table bucket kind : Address} {i : Nat} {acc : Result} {s : State}
    (start : Cursor base 23 s) (regs : RoundRegs s table bucket kind i acc) (inside : i < slots) :
    ∃ t, FramedReplay base s (noReads base [23, 24, 25]) t ∧
      Cursor base (nextSite i) t ∧ RoundRegs t table bucket kind (i + 1) acc := by
  have h23 := site23 start
  let a := writeAt s 10 (s.readReg64 (.gpr 10) + 448#64) (sitePC base 24)
  have aStart : Cursor base 24 a := h23.2
  have ha : a.readReg64 (.gpr 11) = BitVec.ofNat 64 (slots - i) :=
    (write_other s 10 11 _ _ (by decide)).trans regs.remaining
  have h24 := site24 aStart
  let f := compareFlags (a.readReg64 (.gpr 11)) 1
  let b := (writeAt a 11 (a.readReg64 (.gpr 11) - 1#64) (sitePC base 25)).setPState f
  have hb : b.pstate.z = decide (i + 1 = slots) := by
    change f.z = _
    rw [show f.z = decide (a.readReg64 (.gpr 11) = 1#64) from compare_zero _ _, ha]
    simp only [remaining_last i inside]
  have bStart : Cursor base 25 b := h24.2
  have h25 := site25 bStart
  have target : (if !b.pstate.z then (6 : Fin 29) else 26) = nextSite i := by
    rw [hb]
    by_cases endRound : i + 1 = slots
    · simp [nextSite, endRound]
    · simp [nextSite, endRound]
  simp only [target] at h25
  refine ⟨_, h23.1.trans (h24.1.trans h25.1), h25.2, ?_⟩
  constructor <;>
    simp [b, a, pc_read, flags_read, write_read] <;>
    first | exact regs.tally | exact regs.free | exact regs.oldest |
      exact regs.bucketReg | exact regs.kindReg |
      exact (congrArg ((· + 448#64) : Address → Address) regs.index).trans (slot_advance table i) |
      exact (congrArg ((· - 1#64) : Address → Address) regs.remaining).trans (remaining_sub i inside)

theorem free_index {data : Nat → Slot} {bucket kind : Address} {i old : Nat}
    (h : (scanSlots data bucket kind i).free = some old) : old < i := by
  rw [prefix_free] at h
  exact List.mem_range.mp (List.mem_of_find?_eq_some h)

theorem oldest_index {data : Nat → Slot} {bucket kind : Address} {i old : Nat}
    (h : (scanSlots data bucket kind i).oldest = some old) : old < i := by
  have spec := prefix_oldest data bucket kind i
  rw [h] at spec
  exact spec.1

structure TableLease (memory : Memory) (table : Address) : Prop where
  marker : ∀ i < slots, memory.canRead (slotAddress table i + 104#64) 1 = true
  bucket : ∀ i < slots, memory.canRead (slotAddress table i + 105#64) 1 = true
  added : ∀ i < slots, memory.canRead (slotAddress table i + 120#64) 8 = true
  nonzero : ∀ i < slots, slotAddress table i ≠ 0#64

def roundTrace (base table : Address) (data : Nat → Slot) (bucket kind : Address) (i : Nat) :=
  scanBodyTrace base table data bucket kind i (scanSlots data bucket kind i) ++
    noReads base [23, 24, 25]

def scanTrace (base table : Address) (data : Nat → Slot) (bucket kind : Address) (i fuel : Nat) :
    List Observation :=
  match fuel with
  | 0 => []
  | fuel + 1 => roundTrace base table data bucket kind i ++
      scanTrace base table data bucket kind (i + 1) fuel

theorem scan_to_end {base table bucket kind : Address} {memory : Memory} {s : State}
    (i fuel : Nat) (sum : i + fuel = slots)
    (start : Cursor base (if fuel = 0 then 26 else 6) s) (mem : s.mem = memory)
    (lease : TableLease memory table)
    (regs : RoundRegs s table bucket kind i (scanSlots (slotAt memory table) bucket kind i)) :
    ∃ t, FramedReplay base s (scanTrace base table (slotAt memory table) bucket kind i fuel) t ∧
      Cursor base 26 t ∧ RoundRegs t table bucket kind slots (count (slotAt memory table) bucket kind) := by
  induction fuel generalizing i s with
  | zero =>
    have final : i = slots := by omega
    subst i
    exact ⟨s, .done s, start, regs⟩
  | succ fuel ih =>
    have inside : i < slots := by omega
    have cursor : Cursor base 6 s := start
    let data := slotAt memory table
    let acc := scanSlots data bucket kind i
    have body := scan_body cursor regs
      (mem.symm ▸ lease.marker i inside) (mem.symm ▸ lease.bucket i inside)
      (mem.symm ▸ lease.added i inside)
      (fun old older => mem.symm ▸ lease.added old (Nat.lt_trans (oldest_index older) inside))
      (fun old earlier => lease.nonzero old (Nat.lt_trans (free_index earlier) inside))
      (fun old older => lease.nonzero old (Nat.lt_trans (oldest_index older) inside))
    obtain ⟨mid, bodyReplay, midCursor, midRegs⟩ := body
    simp only [mem] at bodyReplay midRegs
    obtain ⟨next, advance, nextCursor, nextRegs⟩ := advanceRound midCursor midRegs inside
    have nextMem : next.mem = memory := advance.kept.memory.trans (bodyReplay.kept.memory.trans mem)
    have cursorNext : Cursor base (if fuel = 0 then 26 else 6) next := by
      have same : (i + 1 = slots) ↔ fuel = 0 := by omega
      simpa only [nextSite, same] using nextCursor
    rw [← prefix_succ] at nextRegs
    obtain ⟨final, remaining, finalCursor, finalRegs⟩ :=
      ih (i + 1) (by omega) cursorNext nextMem nextRegs
    exact ⟨final, (bodyReplay.trans advance).trans remaining, finalCursor, finalRegs⟩

theorem epilogue {base table bucket kind : Address} {s : State} {acc : Result}
    (start : Cursor base 26 s) (regs : RoundRegs s table bucket kind slots acc) :
    ∃ final, FramedReplay base s (noReads base [26, 27, 28]) final ∧
      final.pc = s.readReg64 (.gpr 30) ∧
      final.readReg64 (.gpr 0) = BitVec.ofNat 64 acc.count ∧
      final.readReg64 (.gpr 1) = resultAddress table acc.free ∧
      final.readReg64 (.gpr 2) = resultAddress table acc.oldest := by
  have h26 := site26 start
  have h27 := site27 h26.2
  have h28 := site28 h27.2
  refine ⟨_, h26.1.trans (h27.1.trans h28), ?_, ?_, ?_, ?_⟩
  · simp [write_read, State.setPC]
  · simpa [pc_read, write_read] using regs.tally
  · simpa [pc_read, write_read] using regs.free
  · simpa [pc_read, write_read] using regs.oldest

end Discv5.Model.NodeCount.ARM64
