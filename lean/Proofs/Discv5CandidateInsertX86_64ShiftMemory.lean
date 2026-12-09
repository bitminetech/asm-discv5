import Proofs.Discv5CandidateInsertX86_64ShiftCopy

namespace Discv5.CandidateInsert.X86_64
open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (spillAddress offset_in)
set_option maxRecDepth 4096

theorem readBytes_congr {a b : Mem} {p : Address} {n : Nat}
    (same : ∀ i < n, a.read (p + BitVec.ofNat 64 i) = b.read (p + BitVec.ofNat 64 i)) :
    Discv5.Copy.X86_64.readBytes a p n = Discv5.Copy.X86_64.readBytes b p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [Discv5.Copy.X86_64.readBytes]
    have head := same 0 (by omega)
    simp only [BitVec.add_zero] at head
    rw [head]
    congr 1
    apply ih
    intro i hi
    have next := same (i + 1) (by omega)
    have addr : (p + 1#64) + BitVec.ofNat 64 i = p + BitVec.ofNat 64 (i + 1) := by
      rw [BitVec.add_assoc, show (1#64 : Address) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]
    change a.read ((p + 1#64) + BitVec.ofNat 64 i) = b.read ((p + 1#64) + BitVec.ofNat 64 i)
    rwa [addr]

theorem enteredCopy_outside {a : Authority} {initial s : Cpu} {site next : Site} {src dst : Address} {width : Nat}
    (entry : Entry a initial) (args : CopyArgs a initial s site next src dst width) (p : Address)
    (outside : ¬(stack initial).Contains p) : (enteredCopy initial s next).mem.read p = s.mem.read p := by
  change (s.mem.writeSize .q (s.regs.rsp - 8#64) (copyResume initial next)).read p = _
  rw [args.stackPtr, Discv5.Bucket.X86_64.spill_one_less]
  unfold Mem.writeSize
  apply Discv5.Bucket.X86_64.writeN_outside
  intro j hj eq
  exact outside (eq ▸ slot_inside entry (by decide : 0 < 8) (by decide : 8 ≤ 16) hj)

theorem enteredCopy_table_byte {a : Authority} {initial s : Cpu} {site next : Site} {src dst : Address} {width : Nat}
    (entry : Entry a initial) (args : CopyArgs a initial s site next src dst width) {p : Address}
    (inside : (tableLoan initial).Contains p) : (enteredCopy initial s next).mem.read p = s.mem.read p := by
  apply enteredCopy_outside entry args
  intro stack
  exact table_stack_separate entry p inside stack

theorem enteredCopy_slot {a : Authority} {initial s : Cpu} {site next : Site} {src dst : Address} {width : Nat}
    (entry : Entry a initial) (args : CopyArgs a initial s site next src dst width) {i : Nat}
    (inside : i < capacity) :
    Discv5.Copy.X86_64.readBytes (enteredCopy initial s next).mem (slot initial i) 112 =
      Discv5.Copy.X86_64.readBytes s.mem (slot initial i) 112 := by
  apply readBytes_congr
  intro j hj
  apply enteredCopy_table_byte entry args
  apply slotExtentTable entry inside (by decide : 112 ≤ 112)
  exact offset_in (slotExtentValid entry inside (by decide : 112 ≤ 112)) hj


theorem shiftCopyTable {a : Authority} {initial s : Cpu} {index next : Nat}
    (entry : Entry a initial) (ready : ShiftCall initial s index next)
    (positive : 0 < next) (bound : next < capacity) :
    ∃ t trace, NativeTrace initial.rip (continuation initial) s trace t ∧
      ShiftReturned initial t index next ∧
      Discv5.Copy.X86_64.readBytes t.mem (slot initial next) 112 =
        Discv5.Copy.X86_64.readBytes s.mem (slot initial (next - 1)) 112 ∧
      (∀ i, i < capacity → i ≠ next →
        Discv5.Copy.X86_64.readBytes t.mem (slot initial i) 112 =
        Discv5.Copy.X86_64.readBytes s.mem (slot initial i) 112) ∧
      (∀ p, ¬(stack initial).Contains p → ¬(⟨slot initial next, 112⟩ : Region).Contains p → t.mem.read p = s.mem.read p) ∧ trace.length = 117 := by
  obtain ⟨t, trace, native, returned, values, outside, length, _⟩ := shiftCopy entry ready positive bound
  refine ⟨t, trace, native, returned, ?_, ?_, ?_, length⟩
  · rw [values, enteredCopy_slot entry (shiftCopyArgs entry ready positive bound) (by omega)]
  · intro i inside distinct
    rw [← enteredCopy_slot entry (shiftCopyArgs entry ready positive bound) inside]
    apply readBytes_congr
    intro j hj
    apply outside
    intro destination
    have source : (⟨slot initial i, 112⟩ : Region).Contains (slot initial i + BitVec.ofNat 64 j) :=
      offset_in (slotExtentValid entry inside (by decide : 112 ≤ 112)) hj
    exact slotsDisjoint entry inside bound distinct _ source destination
  · intro p offStack offSlot
    rw [outside p offSlot, enteredCopy_outside entry (shiftCopyArgs entry ready positive bound) p offStack]

end Discv5.CandidateInsert.X86_64
