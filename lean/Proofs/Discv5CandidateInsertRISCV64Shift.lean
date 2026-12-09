import Proofs.Discv5CandidateInsertRISCV64ShiftStep

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def slotByte (p : Placement) (s t : Machine) (i j : Nat) : BitVec 8 :=
  (view p t).byteAt (slot s i + BitVec.ofNat 64 j)

theorem slotByte_mem {p : Placement} {s t u : Machine} {i j : Nat}
    (mem : u.mem[(p.physical (slot s i + BitVec.ofNat 64 j)).toNat]? =
      t.mem[(p.physical (slot s i + BitVec.ofNat 64 j)).toNat]?) :
    slotByte p s u i j = slotByte p s t i j := congrArg (fun x : Option (BitVec 8) => x.getD 0) mem

structure Shifted (p : Placement) (s before after : Machine) (index top : Nat) : Prop where
  slots : ∀ k < capacity, ∀ byte < 112, slotByte p s after k byte =
    slotByte p s before (if index < k ∧ k ≤ top then k-1 else k) byte
  outside : ∀ a, (∀ k, index < k → k ≤ top → ¬(⟨slot s k,112⟩ : Region).Contains a) →
    (Readable p s a ∨ Writable s a) → after.mem[(p.physical a).toNat]? = before.mem[(p.physical a).toNat]?

private theorem shift_end {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ShiftRegisters p s base 45 i i t) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftRegisters p s base 55 i i u ∧ Shifted p s t u i i := by
  let index := BitVec.ofNat 64 i
  have test : (if false then decide (index.toNat < index.toNat) else decide (index.toNat ≤ index.toNat)) = true := by
    simp
  obtain ⟨run, cursor⟩ := start.cursor.orderAt (j := (55 : SiteIndex)) entry .x19 .x20 index index false true 34
    (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
    (by simpa [prepared, Gpr.read, read_put_other] using start.nextReg) rfl test rfl
  refine ⟨_, _, run, ⟨cursor, start.spills.same rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [jumpTo, read_put_other] using start.lookupReg
  · simpa [jumpTo, read_put_other] using start.nodeReg
  · simpa [jumpTo, read_put_other] using start.indexReg
  · simpa [jumpTo, read_put_other] using start.nextReg
  · constructor
    · intro k fit j fj
      rw [if_neg (by omega)]
      rfl
    · intros
      rfl

theorem shift_loop {p : Placement} {s t : Machine} {base : Address} {i j : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ShiftRegisters p s base 45 i j t)
    (within : i ≤ j) (fit : j < capacity) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftRegisters p s base 55 i i u ∧ Shifted p s t u i j := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    by_cases done : j = i
    · subst j
      exact shift_end entry start
    obtain ⟨headTrace, u, head, again, write, frame⟩ := shift_step entry checked start (by omega) fit
    obtain ⟨tailTrace, v, tail, terminal, shifted⟩ := ih (j-1) (by omega) again (by omega) (by omega)
    refine ⟨_, v, head.append tail, terminal, ⟨?_, ?_⟩⟩
    · intro k fits byte byteFit
      rw [shifted.slots k fits byte byteFit]
      by_cases top : j = k
      · subst k
        rw [if_neg (by omega : ¬(i < j ∧ j ≤ j-1)), if_pos ⟨by omega, Nat.le_refl _⟩]
        exact write byte byteFit
      · have sameIndex : (if i < k ∧ k ≤ j-1 then k-1 else k) =
            (if i < k ∧ k ≤ j then k-1 else k) := by
          by_cases index : i < k ∧ k ≤ j
          · rw [if_pos index, if_pos ⟨index.1, by omega⟩]
          · rw [if_neg index, if_neg (by omega)]
        rw [sameIndex]
        let source := if i < k ∧ k ≤ j then k - 1 else k
        have valid : source < capacity := by dsimp [source]; split <;> omega
        have distinct : j ≠ source := by dsimp [source]; split <;> omega
        apply slotByte_mem
        have inside : (⟨slot s source, 112⟩ : Region).Contains (slot s source + BitVec.ofNat 64 byte) :=
          offset_in_region (slot_valid entry valid) byteFit
        exact frame _ (fun hit => slot_disjoint entry fit valid distinct _ hit inside)
          (.inr (.inr (.inr (slot_in_table entry valid inside))))
    · intro a outside readable
      exact (shifted.outside a (fun k left right => outside k left (by omega)) readable).trans
        (frame a (outside j (by omega) (by omega)) readable)


private theorem shift_end_count {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ShiftRegisters p s base 45 i i t) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftRegisters p s base 55 i i u ∧ Shifted p s t u i i ∧ trace.length = 1 := by
  let index := BitVec.ofNat 64 i
  have test : (if false then decide (index.toNat < index.toNat) else decide (index.toNat ≤ index.toNat)) = true := by
    simp
  obtain ⟨run, cursor⟩ := start.cursor.orderAt (j := (55 : SiteIndex)) entry .x19 .x20 index index false true 34
    (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
    (by simpa [prepared, Gpr.read, read_put_other] using start.nextReg) rfl test rfl
  refine ⟨_, _, run, ⟨cursor, start.spills.same rfl, ?_, ?_, ?_, ?_⟩, ?_, rfl⟩
  · simpa [jumpTo, read_put_other] using start.lookupReg
  · simpa [jumpTo, read_put_other] using start.nodeReg
  · simpa [jumpTo, read_put_other] using start.indexReg
  · simpa [jumpTo, read_put_other] using start.nextReg
  · constructor
    · intro k fit j fj
      rw [if_neg (by omega)]
      rfl
    · intros
      rfl

theorem shift_loop_count {p : Placement} {s t : Machine} {base : Address} {i j : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ShiftRegisters p s base 45 i j t)
    (within : i ≤ j) (fit : j < capacity) :
    ∃ trace u, Replay base (link s) t trace u ∧ ShiftRegisters p s base 55 i i u ∧ Shifted p s t u i j ∧ trace.length = 796 * (j - i) + 1 := by
  induction j using Nat.strongRecOn generalizing t with
  | ind j ih =>
    by_cases done : j = i
    · subst j
      simpa using shift_end_count entry start
    obtain ⟨headTrace, u, head, again, write, frame, headLength⟩ := shift_step_count entry checked start (by omega) fit
    obtain ⟨tailTrace, v, tail, terminal, shifted, tailLength⟩ := ih (j-1) (by omega) again (by omega) (by omega)
    refine ⟨_, v, head.append tail, terminal, ⟨?_, ?_⟩, ?_⟩
    · intro k fits byte byteFit
      rw [shifted.slots k fits byte byteFit]
      by_cases top : j = k
      · subst k
        rw [if_neg (by omega : ¬(i < j ∧ j ≤ j-1)), if_pos ⟨by omega, Nat.le_refl _⟩]
        exact write byte byteFit
      · have sameIndex : (if i < k ∧ k ≤ j-1 then k-1 else k) =
            (if i < k ∧ k ≤ j then k-1 else k) := by
          by_cases index : i < k ∧ k ≤ j
          · rw [if_pos index, if_pos ⟨index.1, by omega⟩]
          · rw [if_neg index, if_neg (by omega)]
        rw [sameIndex]
        let source := if i < k ∧ k ≤ j then k - 1 else k
        have valid : source < capacity := by dsimp [source]; split <;> omega
        have distinct : j ≠ source := by dsimp [source]; split <;> omega
        apply slotByte_mem
        have inside : (⟨slot s source, 112⟩ : Region).Contains (slot s source + BitVec.ofNat 64 byte) :=
          offset_in_region (slot_valid entry valid) byteFit
        exact frame _ (fun hit => slot_disjoint entry fit valid distinct _ hit inside)
          (.inr (.inr (.inr (slot_in_table entry valid inside))))
    · intro a outside readable
      exact (shifted.outside a (fun k left right => outside k left (by omega)) readable).trans
        (frame a (outside j (by omega) (by omega)) readable)

    · simp only [List.length_append, headLength, tailLength]
      omega

end Discv5.CandidateInsert.RISCV64
