import Proofs.Discv5CandidateInsertRISCV64Scan

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def shiftTop (p : Placement) (s : Machine) : Nat := min (count p s s) (capacity - 1)

structure ShiftRegisters (p : Placement) (initial : Machine) (base : Address) (site : SiteIndex)
    (index next : Nat) (current : Machine) : Prop where
  cursor : Cursor p initial base site current
  spills : SpillIntact p initial current
  lookupReg : current.regs.get? .x9 = some (lookup initial)
  nodeReg : current.regs.get? .x18 = some (node initial)
  indexReg : current.regs.get? .x19 = some (BitVec.ofNat 64 index)
  nextReg : current.regs.get? .x20 = some (BitVec.ofNat 64 next)

theorem capacity_gate {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 40 i t) (within : i ≤ count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧
      if i < capacity then ShiftRegisters p s base 45 i (shiftTop p s) u ∧ KnownTable p s u
      else Cursor p s base 72 u ∧ SpillIntact p s u ∧ KnownTable p s u := by
  have bound := entry.countLimit
  have fits : i ≤ capacity := Nat.le_trans within bound
  have toNatI := bitvec_index fits
  have toNatN := bitvec_count entry
  obtain ⟨load, testCursor⟩ := start.cursor.addAt (j := (41 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
  let at41 := writeAdvance base 40 t .x17 (0 + (16#12).signExtend 64) (sitePC base 41)
  have limitKnown : Gpr.x17.read (prepared base 41 at41) = some 16 := by
    simp [at41, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
  have indexKnown : Gpr.x19.read (prepared base 41 at41) = some (BitVec.ofNat 64 i) := by
    simpa [at41, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.indexReg
  by_cases allow : i < capacity
  · have test : (if false then decide ((BitVec.ofNat 64 i).toNat < (16#64).toNat)
        else decide ((16#64).toNat ≤ (BitVec.ofNat 64 i).toNat)) = false := by
      change decide (16 ≤ (BitVec.ofNat 64 i).toNat) = false
      rw [toNatI]
      exact decide_eq_false (Nat.not_le_of_lt allow)
    obtain ⟨gate, active⟩ := testCursor.orderAt (j := (42 : SiteIndex)) entry .x19 .x17 _ _ false false 98
      indexKnown limitKnown rfl test rfl
    obtain ⟨limit, next⟩ := active.addAt (j := (43 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
    let at43 := writeAdvance base 42 (jumpTo at41 (sitePC base 42)) .x17
      (0 + (16#12).signExtend 64) (sitePC base 43)
    have loadedCount : Gpr.x20.read (prepared base 43 at43) = some (BitVec.ofNat 64 (count p s s)) := by
      simpa [at43, at41, prepared, Gpr.read, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.countReg
    by_cases full : count p s s = capacity
    · have testCount : (if true then decide ((BitVec.ofNat 64 (count p s s)).toNat < (16#64).toNat)
          else decide ((16#64).toNat ≤ (BitVec.ofNat 64 (count p s s)).toNat)) = false := by
        change decide ((BitVec.ofNat 64 (count p s s)).toNat < 16) = false
        rw [toNatN, full]
        rfl
      obtain ⟨cap, ready⟩ := next.orderAt (j := (44 : SiteIndex)) entry .x20 .x17 _ _ true false 6 loadedCount
        (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl testCount rfl
      obtain ⟨adjust, out⟩ := ready.addAt (j := (45 : SiteIndex)) entry .x20 .zero 0 15 rfl rfl rfl
      refine ⟨_, _, (((load.append gate).append limit).append cap).append adjust, ?_⟩
      rw [if_pos allow]
      refine ⟨⟨out, start.spills.same rfl, ?_, ?_, ?_, ?_⟩, start.table.same rfl⟩
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.nodeReg
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.indexReg
      · simp [shiftTop, full, capacity, Discv5.Reference.CandidateFind.capacity, prepared, Gpr.write,
          writeAdvance, read_put_other, read_put]
    · have below : count p s s ≤ capacity - 1 := by omega
      have testCount : (if true then decide ((BitVec.ofNat 64 (count p s s)).toNat < (16#64).toNat)
          else decide ((16#64).toNat ≤ (BitVec.ofNat 64 (count p s s)).toNat)) = true := by
        change decide ((BitVec.ofNat 64 (count p s s)).toNat < 16) = true
        rw [toNatN]
        change count p s s ≤ 16 at bound
        change count p s s ≠ 16 at full
        exact decide_eq_true (by omega)
      obtain ⟨cap, out⟩ := next.orderAt (j := (45 : SiteIndex)) entry .x20 .x17 _ _ true true 6 loadedCount
        (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl testCount rfl
      refine ⟨_, _, ((load.append gate).append limit).append cap, ?_⟩
      rw [if_pos allow]
      refine ⟨⟨out, start.spills.same rfl, ?_, ?_, ?_, ?_⟩, start.table.same rfl⟩
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.nodeReg
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.indexReg
      · simpa [shiftTop, Nat.min_eq_left below, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.countReg
  · have test : (if false then decide ((BitVec.ofNat 64 i).toNat < (16#64).toNat)
        else decide ((16#64).toNat ≤ (BitVec.ofNat 64 i).toNat)) = true := by
      change decide (16 ≤ (BitVec.ofNat 64 i).toNat) = true
      rw [toNatI]
      exact decide_eq_true (Nat.le_of_not_gt allow)
    obtain ⟨gate, out⟩ := testCursor.orderAt (j := (72 : SiteIndex)) entry .x19 .x17 _ _ false true 98
      indexKnown limitKnown rfl test rfl
    exact ⟨_, _, load.append gate, by rw [if_neg allow]; exact ⟨out, start.spills.same rfl, start.table.same rfl⟩⟩


theorem capacity_gate_bound {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 40 i t) (within : i ≤ count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧
      (if i < capacity then ShiftRegisters p s base 45 i (shiftTop p s) u ∧ KnownTable p s u
      else Cursor p s base 72 u ∧ SpillIntact p s u ∧ KnownTable p s u) ∧ trace.length ≤ 5 := by
  have bound := entry.countLimit
  have fits : i ≤ capacity := Nat.le_trans within bound
  have toNatI := bitvec_index fits
  have toNatN := bitvec_count entry
  obtain ⟨load, testCursor⟩ := start.cursor.addAt (j := (41 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
  let at41 := writeAdvance base 40 t .x17 (0 + (16#12).signExtend 64) (sitePC base 41)
  have limitKnown : Gpr.x17.read (prepared base 41 at41) = some 16 := by
    simp [at41, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
  have indexKnown : Gpr.x19.read (prepared base 41 at41) = some (BitVec.ofNat 64 i) := by
    simpa [at41, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other] using start.indexReg
  by_cases allow : i < capacity
  · have test : (if false then decide ((BitVec.ofNat 64 i).toNat < (16#64).toNat)
        else decide ((16#64).toNat ≤ (BitVec.ofNat 64 i).toNat)) = false := by
      change decide (16 ≤ (BitVec.ofNat 64 i).toNat) = false
      rw [toNatI]
      exact decide_eq_false (Nat.not_le_of_lt allow)
    obtain ⟨gate, active⟩ := testCursor.orderAt (j := (42 : SiteIndex)) entry .x19 .x17 _ _ false false 98
      indexKnown limitKnown rfl test rfl
    obtain ⟨limit, next⟩ := active.addAt (j := (43 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
    let at43 := writeAdvance base 42 (jumpTo at41 (sitePC base 42)) .x17
      (0 + (16#12).signExtend 64) (sitePC base 43)
    have loadedCount : Gpr.x20.read (prepared base 43 at43) = some (BitVec.ofNat 64 (count p s s)) := by
      simpa [at43, at41, prepared, Gpr.read, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.countReg
    by_cases full : count p s s = capacity
    · have testCount : (if true then decide ((BitVec.ofNat 64 (count p s s)).toNat < (16#64).toNat)
          else decide ((16#64).toNat ≤ (BitVec.ofNat 64 (count p s s)).toNat)) = false := by
        change decide ((BitVec.ofNat 64 (count p s s)).toNat < 16) = false
        rw [toNatN, full]
        rfl
      obtain ⟨cap, ready⟩ := next.orderAt (j := (44 : SiteIndex)) entry .x20 .x17 _ _ true false 6 loadedCount
        (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl testCount rfl
      obtain ⟨adjust, out⟩ := ready.addAt (j := (45 : SiteIndex)) entry .x20 .zero 0 15 rfl rfl rfl
      refine ⟨_, _, (((load.append gate).append limit).append cap).append adjust, ?_, by simp [List.length_append]⟩
      rw [if_pos allow]
      refine ⟨⟨out, start.spills.same rfl, ?_, ?_, ?_, ?_⟩, start.table.same rfl⟩
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.nodeReg
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.indexReg
      · simp [shiftTop, full, capacity, Discv5.Reference.CandidateFind.capacity, prepared, Gpr.write,
          writeAdvance, read_put_other, read_put]
    · have below : count p s s ≤ capacity - 1 := by omega
      have testCount : (if true then decide ((BitVec.ofNat 64 (count p s s)).toNat < (16#64).toNat)
          else decide ((16#64).toNat ≤ (BitVec.ofNat 64 (count p s s)).toNat)) = true := by
        change decide ((BitVec.ofNat 64 (count p s s)).toNat < 16) = true
        rw [toNatN]
        change count p s s ≤ 16 at bound
        change count p s s ≠ 16 at full
        exact decide_eq_true (by omega)
      obtain ⟨cap, out⟩ := next.orderAt (j := (45 : SiteIndex)) entry .x20 .x17 _ _ true true 6 loadedCount
        (by simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]) rfl testCount rfl
      refine ⟨_, _, ((load.append gate).append limit).append cap, ?_, by simp [List.length_append]⟩
      rw [if_pos allow]
      refine ⟨⟨out, start.spills.same rfl, ?_, ?_, ?_, ?_⟩, start.table.same rfl⟩
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.lookupReg
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.nodeReg
      · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.indexReg
      · simpa [shiftTop, Nat.min_eq_left below, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using start.countReg
  · have test : (if false then decide ((BitVec.ofNat 64 i).toNat < (16#64).toNat)
        else decide ((16#64).toNat ≤ (BitVec.ofNat 64 i).toNat)) = true := by
      change decide (16 ≤ (BitVec.ofNat 64 i).toNat) = true
      rw [toNatI]
      exact decide_eq_true (Nat.le_of_not_gt allow)
    obtain ⟨gate, out⟩ := testCursor.orderAt (j := (72 : SiteIndex)) entry .x19 .x17 _ _ false true 98
      indexKnown limitKnown rfl test rfl
    exact ⟨_, _, load.append gate, by rw [if_neg allow]; exact ⟨out, start.spills.same rfl, start.table.same rfl⟩, by simp [List.length_append]⟩

end Discv5.CandidateInsert.RISCV64
