import Proofs.Discv5CandidateInsertRISCV64ScanStep

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def nearerAt (p : Placement) (s : Machine) (i : Nat) : Bool :=
  nearer (identifier (view p s) (lookup s)) (readNode (view p s) (node s)) (readSlot p s s i)

def remainingPosition (p : Placement) (s : Machine) (i fuel : Nat) : Nat :=
  i + ((List.range' i fuel).takeWhile (fun j => !nearerAt p s j)).length

theorem position_model (p : Placement) (s : Machine) :
    remainingPosition p s 0 (count p s s) =
      position (identifier (view p s) (lookup s)) (readNode (view p s) (node s)) (active p s s) := by
  unfold remainingPosition position active
  rw [List.takeWhile_map, List.length_map, List.range_eq_range']
  simp only [Nat.zero_add]
  rfl

theorem closer_bit (p : Placement) (s : Machine) (i : Nat) :
    ((closerBit p s i == 0#64) == false) = nearerAt p s i := by
  unfold nearerAt
  rw [closer_selects_nearer]
  unfold closerBit Discv5.Reference.Closer.compare
  dsimp only
  split <;> rfl

private theorem cursor_jump {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    {first last : SiteIndex} (start : ScanCursor p s base first i t)
    (cursor : Cursor p s base last (jumpTo t (sitePC base last))) :
    ScanCursor p s base last i (jumpTo t (sitePC base last)) := by
  refine ⟨cursor, start.spills.same rfl, start.table.same rfl, ?_, ?_, ?_, ?_⟩
  · simpa [jumpTo, read_put_other] using start.lookupReg
  · simpa [jumpTo, read_put_other] using start.nodeReg
  · simpa [jumpTo, read_put_other] using start.indexReg
  · simpa [jumpTo, read_put_other] using start.countReg

theorem scan_end {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 29 i t) (same : i = count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 40 i u := by
  have test : (if false then decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 (count p s s)).toNat)
      else decide ((BitVec.ofNat 64 (count p s s)).toNat ≤ (BitVec.ofNat 64 i).toNat)) = true := by
    subst i
    simp
  obtain ⟨step, cursor⟩ :=
    start.cursor.orderAt (j := (40 : SiteIndex)) entry .x19 .x20 _ _ false true 32
      (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
      (by simpa [prepared, Gpr.read, read_put_other] using start.countReg) rfl test rfl
  exact ⟨_, _, step, cursor_jump start cursor⟩

private theorem scan_hit {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 37 i t)
    (ret : t.regs.get? .x10 = some (closerBit p s i)) (decision : nearerAt p s i = true) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 40 i u := by
  have test := (closer_bit p s i).trans decision
  obtain ⟨step, cursor⟩ :=
    start.cursor.branchAt (j := (40 : SiteIndex)) entry .x10 (closerBit p s i) false true 6
      (by simpa [prepared, Gpr.read, read_put_other] using ret) rfl test rfl
  exact ⟨_, _, step, cursor_jump start cursor⟩

private theorem scan_miss {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 37 i t)
    (ret : t.regs.get? .x10 = some (closerBit p s i)) (decision : nearerAt p s i = false) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 29 (i + 1) u := by
  have test := (closer_bit p s i).trans decision
  obtain ⟨step, cursor⟩ :=
    start.cursor.branchAt (j := (38 : SiteIndex)) entry .x10 (closerBit p s i) false false 6
      (by simpa [prepared, Gpr.read, read_put_other] using ret) rfl test rfl
  have moved := cursor_jump start cursor
  obtain ⟨add, next⟩ :=
    cursor.addAt (j := (39 : SiteIndex)) entry .x19 .x19 (BitVec.ofNat 64 i) 1
      (by simpa [prepared, Gpr.read, read_put_other] using moved.indexReg) rfl rfl
  obtain ⟨back, done⟩ := next.jumpAt (j := (29 : SiteIndex)) entry (-30) rfl rfl
  refine ⟨_, _, (step.append add).append back,
    ⟨done, start.spills.same rfl, start.table.same rfl, ?_, ?_, ?_, ?_⟩⟩
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.nodeReg
  · simp [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other, read_put]
    exact (BitVec.ofNat_add ..).symm
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.countReg

theorem scan_order {p : Placement} {s t : Machine} {base : Address} {i fuel : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ScanCursor p s base 29 i t)
    (remaining : i + fuel = count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧
      ScanCursor p s base 40 (remainingPosition p s i fuel) u := by
  induction fuel generalizing i t with
  | zero =>
    obtain ⟨trace, u, run, out⟩ := scan_end entry start (by omega)
    exact ⟨trace, u, run, by simpa [remainingPosition, List.range'] using out⟩
  | succ fuel ih =>
    obtain ⟨_, u, head, inspected, returned⟩ := closer_call entry checked start (by omega)
    cases decision : nearerAt p s i with
    | true =>
      obtain ⟨_, v, hit, out⟩ := scan_hit entry inspected returned decision
      exact ⟨_, v, head.append hit, by simpa [remainingPosition, List.range'_succ, List.takeWhile, decision] using out⟩
    | false =>
      obtain ⟨_, v, miss, next⟩ := scan_miss entry inspected returned decision
      obtain ⟨_, w, tail, out⟩ := ih next (by omega)
      have index : remainingPosition p s i (fuel + 1) = remainingPosition p s (i + 1) fuel := by
        simp [remainingPosition, List.range'_succ, decision]
        omega
      exact ⟨_, w, (head.append miss).append tail, index.symm ▸ out⟩


theorem scan_end_count {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 29 i t) (same : i = count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 40 i u ∧ trace.length = 1 := by
  have test : (if false then decide ((BitVec.ofNat 64 i).toNat < (BitVec.ofNat 64 (count p s s)).toNat)
      else decide ((BitVec.ofNat 64 (count p s s)).toNat ≤ (BitVec.ofNat 64 i).toNat)) = true := by
    subst i
    simp
  obtain ⟨step, cursor⟩ :=
    start.cursor.orderAt (j := (40 : SiteIndex)) entry .x19 .x20 _ _ false true 32
      (by simpa [prepared, Gpr.read, read_put_other] using start.indexReg)
      (by simpa [prepared, Gpr.read, read_put_other] using start.countReg) rfl test rfl
  exact ⟨_, _, step, cursor_jump start cursor, rfl⟩

private theorem scan_hit_count {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 37 i t)
    (ret : t.regs.get? .x10 = some (closerBit p s i)) (decision : nearerAt p s i = true) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 40 i u ∧ trace.length = 1 := by
  have test := (closer_bit p s i).trans decision
  obtain ⟨step, cursor⟩ :=
    start.cursor.branchAt (j := (40 : SiteIndex)) entry .x10 (closerBit p s i) false true 6
      (by simpa [prepared, Gpr.read, read_put_other] using ret) rfl test rfl
  exact ⟨_, _, step, cursor_jump start cursor, rfl⟩

private theorem scan_miss_count {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (start : ScanCursor p s base 37 i t)
    (ret : t.regs.get? .x10 = some (closerBit p s i)) (decision : nearerAt p s i = false) :
    ∃ trace u, Replay base (link s) t trace u ∧ ScanCursor p s base 29 (i + 1) u ∧ trace.length = 3 := by
  have test := (closer_bit p s i).trans decision
  obtain ⟨step, cursor⟩ :=
    start.cursor.branchAt (j := (38 : SiteIndex)) entry .x10 (closerBit p s i) false false 6
      (by simpa [prepared, Gpr.read, read_put_other] using ret) rfl test rfl
  have moved := cursor_jump start cursor
  obtain ⟨add, next⟩ :=
    cursor.addAt (j := (39 : SiteIndex)) entry .x19 .x19 (BitVec.ofNat 64 i) 1
      (by simpa [prepared, Gpr.read, read_put_other] using moved.indexReg) rfl rfl
  obtain ⟨back, done⟩ := next.jumpAt (j := (29 : SiteIndex)) entry (-30) rfl rfl
  refine ⟨_, _, (step.append add).append back,
    ⟨done, start.spills.same rfl, start.table.same rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.lookupReg
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.nodeReg
  · simp [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other, read_put]
    exact (BitVec.ofNat_add ..).symm
  · simpa [prepared, Gpr.write, jumpTo, writeAdvance, read_put_other] using start.countReg
  · simp [List.length_append]

theorem scan_order_bound {p : Placement} {s t : Machine} {base : Address} {i fuel : Nat}
    (entry : Entry p s base) (checked : Checked) (start : ScanCursor p s base 29 i t)
    (remaining : i + fuel = count p s s) :
    ∃ trace u, Replay base (link s) t trace u ∧
      ScanCursor p s base 40 (remainingPosition p s i fuel) u ∧ trace.length ≤ 398 * fuel + 1 := by
  induction fuel generalizing i t with
  | zero =>
    obtain ⟨trace, u, run, out, size⟩ := scan_end_count entry start (by omega)
    exact ⟨trace, u, run, by simpa [remainingPosition, List.range'] using out, by omega⟩
  | succ fuel ih =>
    obtain ⟨_, u, head, inspected, returned, headBound⟩ := closer_call_bound entry checked start (by omega)
    cases decision : nearerAt p s i with
    | true =>
      obtain ⟨_, v, hit, out, hitLength⟩ := scan_hit_count entry inspected returned decision
      refine ⟨_, v, head.append hit, by simpa [remainingPosition, List.range'_succ, List.takeWhile, decision] using out, ?_⟩
      simp only [List.length_append, hitLength]
      omega
    | false =>
      obtain ⟨_, v, miss, next, missLength⟩ := scan_miss_count entry inspected returned decision
      obtain ⟨_, w, tail, out, tailBound⟩ := ih next (by omega)
      have index : remainingPosition p s i (fuel + 1) = remainingPosition p s (i + 1) fuel := by
        simp [remainingPosition, List.range'_succ, decision]
        omega
      refine ⟨_, w, (head.append miss).append tail, index.symm ▸ out, ?_⟩
      simp only [List.length_append, missLength]
      omega

end Discv5.CandidateInsert.RISCV64
