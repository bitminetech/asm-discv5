import Proofs.Discv5CandidateInsertRISCV64Stores

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM Discv5.RISCV64.LinkedFetch
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view patchWord savedGpr)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

def incrementedCount (p : Placement) (s : Machine) : Nat := min (count p s s + 1) capacity

private theorem capped_count {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (ready : InstallRegisters p s base 64 i t)
    (previous : mappedBytes (view p t) (countAddress s) 8 = BitVec.ofNat 64 (count p s s)) :
    ∃ trace u, Replay base (link s) t trace u ∧ InstallRegisters p s base 69 i u ∧
      u.regs.get? .x5 = some (BitVec.ofNat 64 (incrementedCount p s)) ∧ u.mem = t.mem := by
  have width : ∀ j < 8, Readable p s (countAddress s + BitVec.ofNat 64 j) :=
    fun j fits => .inr (.inr (.inr (.inl (table_within_lookup entry (count_span entry j fits)))))
  have aligned : (countAddress s).toNat % 8 = 0 := by
    rw [count_nat entry]
    have h := entry.lookupAligned
    omega
  obtain ⟨read, r⟩ := ready.cursor.loadAt (j := (65 : SiteIndex)) entry .x9 .x5 (lookup s) 48
    (by simpa [prepared, Gpr.read, read_put_other] using ready.lookupReg) width aligned rfl rfl
  obtain ⟨inc, c⟩ := r.addAt (j := (66 : SiteIndex)) entry .x5 .x5 (BitVec.ofNat 64 (count p s s)) 1
    (by
      simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
      exact previous) rfl rfl
  obtain ⟨limit, l⟩ := c.addAt (j := (67 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
  let t65 := writeAdvance base 64 t .x5 (mappedBytes (view p t) (countAddress s) 8) (sitePC base 65)
  let t66 := writeAdvance base 65 t65 .x5 (BitVec.ofNat 64 (count p s s) + (1#12).signExtend 64) (sitePC base 66)
  let t67 := writeAdvance base 66 t66 .x17 (0 + (16#12).signExtend 64) (sitePC base 67)
  let added := BitVec.ofNat 64 (count p s s + 1)
  have sum : BitVec.ofNat 64 (count p s s) + (1#12).signExtend 64 = added := by
    exact (BitVec.ofNat_add ..).symm
  have amount : Gpr.x5.read (prepared base 67 t67) = some added := by
    simp [t67, t66, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
    exact sum
  have itsLimit : Gpr.x17.read (prepared base 67 t67) = some 16 := by
    simp [t67, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
  have bound := entry.countLimit
  have toNat : added.toNat = count p s s + 1 := by
    unfold added
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    change count p s s ≤ 16 at bound
    omega
  by_cases allowed : count p s s + 1 ≤ capacity
  · have test : (if false then decide ((16#64).toNat < added.toNat) else decide (added.toNat ≤ (16#64).toNat)) = true := by
      change decide (added.toNat ≤ 16) = true
      rw [toNat]
      exact decide_eq_true allowed
    obtain ⟨run, out⟩ := l.orderAt (j := (69 : SiteIndex)) entry .x17 .x5 16 added false true 6 itsLimit amount rfl test rfl
    refine ⟨_, _, (((read.append inc).append limit).append run), ⟨out, ready.spills.same rfl, ?_, ?_⟩, ?_, rfl⟩
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.lookupReg
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.slotReg
    · simp [incrementedCount, Nat.min_eq_left allowed, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other,
        read_put, BitVec.ofNat_add]
  · have test : (if false then decide ((16#64).toNat < added.toNat) else decide (added.toNat ≤ (16#64).toNat)) = false := by
      change decide (added.toNat ≤ 16) = false
      rw [toNat]
      exact decide_eq_false allowed
    obtain ⟨run, capped⟩ := l.orderAt (j := (68 : SiteIndex)) entry .x17 .x5 16 added false false 6 itsLimit amount rfl test rfl
    obtain ⟨move, out⟩ := capped.addAt (j := (69 : SiteIndex)) entry .x5 .zero 0 16 rfl rfl rfl
    refine ⟨_, _, (((read.append inc).append limit).append run).append move,
      ⟨out, ready.spills.same rfl, ?_, ?_⟩, ?_, rfl⟩
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.lookupReg
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.slotReg
    · unfold incrementedCount
      rw [Nat.min_eq_right (Nat.le_of_not_ge allowed)]
      simp [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other, read_put]
      rfl

theorem commit_count {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (ready : InstallRegisters p s base 64 i t)
    (previous : mappedBytes (view p t) (countAddress s) 8 = BitVec.ofNat 64 (count p s s)) :
    ∃ trace u, Replay base (link s) t trace u ∧ Frame p s u ∧
      u.regs.get? .PC = some (link s) ∧ u.regs.get? .x10 = some 1 ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ j < 13, savedGpr u j = savedGpr s j) ∧
      count p s u = incrementedCount p s ∧
      (∀ a, ¬(⟨countAddress s,8⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) := by
  obtain ⟨trace, before, cap, c, value, memory⟩ := capped_count entry ready previous
  have width : ∀ j < 8, Writable s (countAddress s + BitVec.ofNat 64 j) :=
    fun j fit => .inr (.inr (count_span entry j fit))
  have aligned : (countAddress s).toNat % 8 = 0 := by
    rw [count_nat entry]
    have h := entry.lookupAligned
    omega
  obtain ⟨write, w⟩ := c.cursor.storeAt (j := (70 : SiteIndex)) entry .x5 .x9 (lookup s)
    (BitVec.ofNat 64 (incrementedCount p s)) 48
    (by simpa [prepared, Gpr.read, read_put_other] using c.lookupReg)
    (by simpa [prepared, Gpr.read, read_put_other] using value) width aligned rfl rfl
  let written := patchWord (prepared base 69 before) (p.physical (countAddress s)) (BitVec.ofNat 64 (incrementedCount p s))
  let at70 := put written .PC (sitePC base 70)
  have span : Span ⟨countAddress s,8⟩ (countAddress s) 8 := by
    intro j fit
    apply offset_in_region _ fit
    have valid := table_valid entry
    change (countAddress s).toNat + 1800 ≤ 2^64 at valid
    change (countAddress s).toNat + 8 ≤ 2^64
    omega
  have memoryFrame (a : Address) (outside : ¬(⟨countAddress s,8⟩ : Region).Contains a)
      (legal : Readable p s a ∨ Writable s a) :
      at70.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]? := by
    have patch := patch_outside_loan (t := prepared base 69 before) (value := BitVec.ofNat 64 (incrementedCount p s))
      entry span width aligned outside legal
    exact patch.trans (congrArg (fun m => m[(p.physical a).toNat]?) memory)
  have intact : SpillIntact p s at70 := by
    intro a sp
    have outside : ¬(⟨countAddress s,8⟩ : Region).Contains a := by
      intro overlap
      apply entry.stackSeparate a (.inl sp)
      apply table_within_lookup entry
      change (countAddress s).toNat ≤ a.toNat ∧ a.toNat < (countAddress s).toNat + 8 at overlap
      change (countAddress s).toNat ≤ a.toNat ∧ a.toNat < (countAddress s).toNat + 1800
      omega
    exact (memoryFrame a outside (.inr (.inl sp))).trans (ready.spills a sp)
  obtain ⟨success, next⟩ := w.addAt (j := (71 : SiteIndex)) entry .x10 .zero 0 1 rfl rfl rfl
  obtain ⟨jump, exit⟩ := next.jumpAt (j := (73 : SiteIndex)) entry 4 rfl rfl
  let beforeExit := jumpTo (writeAdvance base 70 at70 .x10 (0 + (1#12).signExtend 64) (sitePC base 71)) (sitePC base 73)
  obtain ⟨tail, u, last, frame, pc, ret, sp, saved, mem⟩ :=
    exit_candidate_insert entry exit.frame exit.pc exit.stack (intact.same (rfl : beforeExit.mem = at70.mem))
  refine ⟨_, u, (((cap.append write).append success).append jump).append last, frame, pc,
    ret.trans ?_, sp, saved, ?_, ?_⟩
  · simp [beforeExit, jumpTo, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  · have data : mappedBytes (view p u) (countAddress s) 8 = BitVec.ofNat 64 (incrementedCount p s) := by
      have baseBytes := patch_mapped_bytes (t := prepared base 69 before) entry
        (BitVec.ofNat 64 (incrementedCount p s)) width aligned
      change mappedBytes (view p at70) (countAddress s) 8 = _ at baseBytes
      unfold view at baseBytes ⊢
      rw [show u.mem = at70.mem from mem]
      exact baseBytes
    rw [count, data, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have bound : incrementedCount p s ≤ 16 := Nat.min_le_right _ _
    omega
  · intro a outside legal
    exact (congrArg (fun m => m[(p.physical a).toNat]?) mem).trans (memoryFrame a outside legal)


private theorem capped_count_bound {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (ready : InstallRegisters p s base 64 i t)
    (previous : mappedBytes (view p t) (countAddress s) 8 = BitVec.ofNat 64 (count p s s)) :
    ∃ trace u, Replay base (link s) t trace u ∧ InstallRegisters p s base 69 i u ∧
      u.regs.get? .x5 = some (BitVec.ofNat 64 (incrementedCount p s)) ∧ u.mem = t.mem ∧ trace.length ≤ 5 := by
  have width : ∀ j < 8, Readable p s (countAddress s + BitVec.ofNat 64 j) :=
    fun j fits => .inr (.inr (.inr (.inl (table_within_lookup entry (count_span entry j fits)))))
  have aligned : (countAddress s).toNat % 8 = 0 := by
    rw [count_nat entry]
    have h := entry.lookupAligned
    omega
  obtain ⟨read, r⟩ := ready.cursor.loadAt (j := (65 : SiteIndex)) entry .x9 .x5 (lookup s) 48
    (by simpa [prepared, Gpr.read, read_put_other] using ready.lookupReg) width aligned rfl rfl
  obtain ⟨inc, c⟩ := r.addAt (j := (66 : SiteIndex)) entry .x5 .x5 (BitVec.ofNat 64 (count p s s)) 1
    (by
      simp [prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
      exact previous) rfl rfl
  obtain ⟨limit, l⟩ := c.addAt (j := (67 : SiteIndex)) entry .x17 .zero 0 16 rfl rfl rfl
  let t65 := writeAdvance base 64 t .x5 (mappedBytes (view p t) (countAddress s) 8) (sitePC base 65)
  let t66 := writeAdvance base 65 t65 .x5 (BitVec.ofNat 64 (count p s s) + (1#12).signExtend 64) (sitePC base 66)
  let t67 := writeAdvance base 66 t66 .x17 (0 + (16#12).signExtend 64) (sitePC base 67)
  let added := BitVec.ofNat 64 (count p s s + 1)
  have sum : BitVec.ofNat 64 (count p s s) + (1#12).signExtend 64 = added := by
    exact (BitVec.ofNat_add ..).symm
  have amount : Gpr.x5.read (prepared base 67 t67) = some added := by
    simp [t67, t66, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
    exact sum
  have itsLimit : Gpr.x17.read (prepared base 67 t67) = some 16 := by
    simp [t67, prepared, Gpr.read, Gpr.write, writeAdvance, read_put_other, read_put]
  have bound := entry.countLimit
  have toNat : added.toNat = count p s s + 1 := by
    unfold added
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    change count p s s ≤ 16 at bound
    omega
  by_cases allowed : count p s s + 1 ≤ capacity
  · have test : (if false then decide ((16#64).toNat < added.toNat) else decide (added.toNat ≤ (16#64).toNat)) = true := by
      change decide (added.toNat ≤ 16) = true
      rw [toNat]
      exact decide_eq_true allowed
    obtain ⟨run, out⟩ := l.orderAt (j := (69 : SiteIndex)) entry .x17 .x5 16 added false true 6 itsLimit amount rfl test rfl
    refine ⟨_, _, (((read.append inc).append limit).append run), ⟨out, ready.spills.same rfl, ?_, ?_⟩, ?_, rfl, by simp [List.length_append]⟩
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.lookupReg
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.slotReg
    · simp [incrementedCount, Nat.min_eq_left allowed, prepared, Gpr.write, writeAdvance, jumpTo, read_put_other,
        read_put, BitVec.ofNat_add]
  · have test : (if false then decide ((16#64).toNat < added.toNat) else decide (added.toNat ≤ (16#64).toNat)) = false := by
      change decide (added.toNat ≤ 16) = false
      rw [toNat]
      exact decide_eq_false allowed
    obtain ⟨run, capped⟩ := l.orderAt (j := (68 : SiteIndex)) entry .x17 .x5 16 added false false 6 itsLimit amount rfl test rfl
    obtain ⟨move, out⟩ := capped.addAt (j := (69 : SiteIndex)) entry .x5 .zero 0 16 rfl rfl rfl
    refine ⟨_, _, (((read.append inc).append limit).append run).append move,
      ⟨out, ready.spills.same rfl, ?_, ?_⟩, ?_, rfl, by simp [List.length_append]⟩
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.lookupReg
    · simpa [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other] using ready.slotReg
    · unfold incrementedCount
      rw [Nat.min_eq_right (Nat.le_of_not_ge allowed)]
      simp [prepared, Gpr.write, writeAdvance, jumpTo, read_put_other, read_put]
      rfl

theorem commit_count_bound {p : Placement} {s t : Machine} {base : Address} {i : Nat}
    (entry : Entry p s base) (ready : InstallRegisters p s base 64 i t)
    (previous : mappedBytes (view p t) (countAddress s) 8 = BitVec.ofNat 64 (count p s s)) :
    ∃ trace u, Replay base (link s) t trace u ∧ Frame p s u ∧
      u.regs.get? .PC = some (link s) ∧ u.regs.get? .x10 = some 1 ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ j < 13, savedGpr u j = savedGpr s j) ∧
      count p s u = incrementedCount p s ∧
      (∀ a, ¬(⟨countAddress s,8⟩ : Region).Contains a → (Readable p s a ∨ Writable s a) →
        u.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]?) ∧ trace.length ≤ 23 := by
  obtain ⟨trace, before, cap, c, value, memory, capBound⟩ := capped_count_bound entry ready previous
  have width : ∀ j < 8, Writable s (countAddress s + BitVec.ofNat 64 j) :=
    fun j fit => .inr (.inr (count_span entry j fit))
  have aligned : (countAddress s).toNat % 8 = 0 := by
    rw [count_nat entry]
    have h := entry.lookupAligned
    omega
  obtain ⟨write, w⟩ := c.cursor.storeAt (j := (70 : SiteIndex)) entry .x5 .x9 (lookup s)
    (BitVec.ofNat 64 (incrementedCount p s)) 48
    (by simpa [prepared, Gpr.read, read_put_other] using c.lookupReg)
    (by simpa [prepared, Gpr.read, read_put_other] using value) width aligned rfl rfl
  let written := patchWord (prepared base 69 before) (p.physical (countAddress s)) (BitVec.ofNat 64 (incrementedCount p s))
  let at70 := put written .PC (sitePC base 70)
  have span : Span ⟨countAddress s,8⟩ (countAddress s) 8 := by
    intro j fit
    apply offset_in_region _ fit
    have valid := table_valid entry
    change (countAddress s).toNat + 1800 ≤ 2^64 at valid
    change (countAddress s).toNat + 8 ≤ 2^64
    omega
  have memoryFrame (a : Address) (outside : ¬(⟨countAddress s,8⟩ : Region).Contains a)
      (legal : Readable p s a ∨ Writable s a) :
      at70.mem[(p.physical a).toNat]? = t.mem[(p.physical a).toNat]? := by
    have patch := patch_outside_loan (t := prepared base 69 before) (value := BitVec.ofNat 64 (incrementedCount p s))
      entry span width aligned outside legal
    exact patch.trans (congrArg (fun m => m[(p.physical a).toNat]?) memory)
  have intact : SpillIntact p s at70 := by
    intro a sp
    have outside : ¬(⟨countAddress s,8⟩ : Region).Contains a := by
      intro overlap
      apply entry.stackSeparate a (.inl sp)
      apply table_within_lookup entry
      change (countAddress s).toNat ≤ a.toNat ∧ a.toNat < (countAddress s).toNat + 8 at overlap
      change (countAddress s).toNat ≤ a.toNat ∧ a.toNat < (countAddress s).toNat + 1800
      omega
    exact (memoryFrame a outside (.inr (.inl sp))).trans (ready.spills a sp)
  obtain ⟨success, next⟩ := w.addAt (j := (71 : SiteIndex)) entry .x10 .zero 0 1 rfl rfl rfl
  obtain ⟨jump, exit⟩ := next.jumpAt (j := (73 : SiteIndex)) entry 4 rfl rfl
  let beforeExit := jumpTo (writeAdvance base 70 at70 .x10 (0 + (1#12).signExtend 64) (sitePC base 71)) (sitePC base 73)
  obtain ⟨tail, u, last, frame, pc, ret, sp, saved, mem, tailLength⟩ :=
    exit_candidate_insert_count entry exit.frame exit.pc exit.stack (intact.same (rfl : beforeExit.mem = at70.mem))
  refine ⟨_, u, (((cap.append write).append success).append jump).append last, frame, pc,
    ret.trans ?_, sp, saved, ?_, ?_, ?_⟩
  · simp [beforeExit, jumpTo, prepared, Gpr.write, writeAdvance, read_put_other, read_put]
  · have data : mappedBytes (view p u) (countAddress s) 8 = BitVec.ofNat 64 (incrementedCount p s) := by
      have baseBytes := patch_mapped_bytes (t := prepared base 69 before) entry
        (BitVec.ofNat 64 (incrementedCount p s)) width aligned
      change mappedBytes (view p at70) (countAddress s) 8 = _ at baseBytes
      unfold view at baseBytes ⊢
      rw [show u.mem = at70.mem from mem]
      exact baseBytes
    rw [count, data, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
    have bound : incrementedCount p s ≤ 16 := Nat.min_le_right _ _
    omega
  · intro a outside legal
    exact (congrArg (fun m => m[(p.physical a).toNat]?) mem).trans (memoryFrame a outside legal)

  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero, tailLength]
    omega

end Discv5.CandidateInsert.RISCV64
