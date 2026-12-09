import Proofs.Discv5CandidateInsertRISCV64FindCall

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 4096

def KnownTable (p : Placement) (s t : Machine) : Prop :=
  ∀ a, (lookupLoan s).Contains a → (view p t).byteAt a = (view p s).byteAt a

theorem KnownTable.same {p : Placement} {s t u : Machine}
    (table : KnownTable p s t) (memory : u.mem = t.mem) : KnownTable p s u := by
  intro a inside
  change (u.mem[(p.physical a).toNat]?).getD 0 = _
  rw [memory]
  exact table a inside

structure ScanCursor (p : Placement) (s : Machine) (base : Address) (site : SiteIndex)
    (i : Nat) (t : Machine) : Prop where
  cursor : Cursor p s base site t
  spills : SpillIntact p s t
  table : KnownTable p s t
  lookupReg : t.regs.get? .x9 = some (lookup s)
  nodeReg : t.regs.get? .x18 = some (node s)
  indexReg : t.regs.get? .x19 = some (BitVec.ofNat 64 i)
  countReg : t.regs.get? .x20 = some (BitVec.ofNat 64 (count p s s))

theorem count_word {p : Placement} {s t : Machine} {base : Address}
    (entry : Entry p s base) (table : KnownTable p s t) :
    mappedBytes (view p t) (countAddress s) 8 = BitVec.ofNat 64 (count p s s) := by
  have h : mappedBytes (view p t) (countAddress s) 8 = mappedBytes (view p s) (countAddress s) 8 := by
    apply mappedBytes_congr_at
    intro j fit
    exact table _ (table_within_lookup entry (count_span entry j fit))
  rw [h]
  rw [count, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem reject_duplicate {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (checked : Checked)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s))
    (duplicate : alreadyKnown (readNode (view p s) (node s)) (active p s s) = true) :
    ∃ trace u, Replay base (link s) s trace u ∧ Frame p s u ∧
      u.regs.get? .PC = some (link s) ∧ u.regs.get? .x10 = some 0 ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr u i = savedGpr s i) ∧ KnownTable p s u := by
  obtain ⟨first, t, run, cursor, spills, _, _, before, memory, lookupReg, nodeReg, ret, table⟩ :=
    find_call entry checked distinct
  obtain ⟨v, result, test⟩ := find_result_present entry memory lookupReg nodeReg ret
  have branchTest : ((v == 0#64) == false) = true := by
    cases h : v == 0#64 <;> simp_all [bne]
  have known : Gpr.x10.read (prepared base 26 t) = some v :=
    (read_put_other _ _ _ _ (by decide)).trans result
  obtain ⟨branchRun, branchDone⟩ :=
    cursor.branchAt (j := (72 : SiteIndex)) entry .x10 v false true 140 known rfl branchTest rfl
  obtain ⟨last, u, exit, frame, pc, result, sp, saved, unmoved⟩ :=
    rejected_exit entry branchDone (spills.same rfl)
  exact ⟨_, u, (run.append branchRun).append exit, frame, pc, result, sp, saved, KnownTable.same table unmoved⟩

theorem scan_setup {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (checked : Checked)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s))
    (fresh : alreadyKnown (readNode (view p s) (node s)) (active p s s) = false) :
    ∃ trace u, Replay base (link s) s trace u ∧ ScanCursor p s base 29 0 u := by
  obtain ⟨first, t, run, cursor, spills, x9, x18, before, memory, lookupReg, nodeReg, ret, table⟩ :=
    find_call entry checked distinct
  obtain ⟨v, result, test⟩ := find_result_present entry memory lookupReg nodeReg ret
  have branchTest : ((v == 0#64) == false) = false := by
    cases h : v == 0#64 <;> simp_all [bne]
  have known : Gpr.x10.read (prepared base 26 t) = some v :=
    (read_put_other _ _ _ _ (by decide)).trans result
  let a := jumpTo t (sitePC base 27)
  obtain ⟨branchRun, ca⟩ :=
    cursor.branchAt (j := (27 : SiteIndex)) entry .x10 v false false 140 known rfl branchTest rfl
  have reads (k : Nat) (fit : k < 8) : Readable p s (lookup s + (48#12).signExtend 64 + BitVec.ofNat 64 k) :=
    .inr (.inr (.inr (.inl (table_within_lookup entry (count_span entry k fit)))))
  have aligned : (countAddress s).toNat % 8 = 0 := by
    rw [count_nat entry]
    have h := entry.lookupAligned
    omega
  obtain ⟨read, cb⟩ :=
    ca.loadAt (j := (28 : SiteIndex)) entry .x9 .x20 (lookup s) 48
      (by simpa [prepared, Gpr.read, jumpTo, read_put_other] using x9) reads aligned rfl rfl
  obtain ⟨clear, cc⟩ := cb.addAt (j := (29 : SiteIndex)) entry .x19 .zero 0 0 rfl rfl rfl
  have bytes : mappedBytes (view p a) (countAddress s) 8 = BitVec.ofNat 64 (count p s s) :=
    count_word entry (KnownTable.same table rfl)
  refine ⟨_, _, ((run.append branchRun).append read).append clear,
    ⟨cc, spills.same rfl, KnownTable.same table rfl, ?_, ?_, ?_, ?_⟩⟩
  · simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using x9
  · simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using x18
  · simp [Gpr.write, writeAdvance, read_put_other, read_put]
  · change _ = some (BitVec.ofNat 64 (count p s s))
    simp [Gpr.write, writeAdvance, prepared, read_put_other, read_put]
    exact bytes


theorem reject_duplicate_bound {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (checked : Checked)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s))
    (duplicate : alreadyKnown (readNode (view p s) (node s)) (active p s s) = true) :
    ∃ trace u, Replay base (link s) s trace u ∧ Frame p s u ∧
      u.regs.get? .PC = some (link s) ∧ u.regs.get? .x10 = some 0 ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr u i = savedGpr s i) ∧ KnownTable p s u ∧ trace.length ≤ 5250 := by
  obtain ⟨first, t, run, cursor, spills, _, _, ⟨before, memory, lookupReg, nodeReg, ret, table⟩, prefixBound⟩ :=
    find_call_bound entry checked distinct
  obtain ⟨v, result, test⟩ := find_result_present entry memory lookupReg nodeReg ret
  have branchTest : ((v == 0#64) == false) = true := by
    cases h : v == 0#64 <;> simp_all [bne]
  have known : Gpr.x10.read (prepared base 26 t) = some v :=
    (read_put_other _ _ _ _ (by decide)).trans result
  obtain ⟨branchRun, branchDone⟩ :=
    cursor.branchAt (j := (72 : SiteIndex)) entry .x10 v false true 140 known rfl branchTest rfl
  obtain ⟨last, u, exit, frame, pc, result, sp, saved, unmoved, exitLength⟩ :=
    rejected_exit_count entry branchDone (spills.same rfl)
  refine ⟨_, u, (run.append branchRun).append exit, frame, pc, result, sp, saved, KnownTable.same table unmoved, ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero, exitLength]
  omega

theorem scan_setup_bound {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (checked : Checked)
    (distinct : identifier (view p s) (localId p s) ≠ identifier (view p s) (node s))
    (fresh : alreadyKnown (readNode (view p s) (node s)) (active p s s) = false) :
    ∃ trace u, Replay base (link s) s trace u ∧ ScanCursor p s base 29 0 u ∧ trace.length ≤ 5236 := by
  obtain ⟨first, t, run, cursor, spills, x9, x18, ⟨before, memory, lookupReg, nodeReg, ret, table⟩, prefixBound⟩ :=
    find_call_bound entry checked distinct
  obtain ⟨v, result, test⟩ := find_result_present entry memory lookupReg nodeReg ret
  have branchTest : ((v == 0#64) == false) = false := by
    cases h : v == 0#64 <;> simp_all [bne]
  have known : Gpr.x10.read (prepared base 26 t) = some v :=
    (read_put_other _ _ _ _ (by decide)).trans result
  let a := jumpTo t (sitePC base 27)
  obtain ⟨branchRun, ca⟩ :=
    cursor.branchAt (j := (27 : SiteIndex)) entry .x10 v false false 140 known rfl branchTest rfl
  have reads (k : Nat) (fit : k < 8) : Readable p s (lookup s + (48#12).signExtend 64 + BitVec.ofNat 64 k) :=
    .inr (.inr (.inr (.inl (table_within_lookup entry (count_span entry k fit)))))
  have aligned : (countAddress s).toNat % 8 = 0 := by
    rw [count_nat entry]
    have h := entry.lookupAligned
    omega
  obtain ⟨read, cb⟩ :=
    ca.loadAt (j := (28 : SiteIndex)) entry .x9 .x20 (lookup s) 48
      (by simpa [prepared, Gpr.read, jumpTo, read_put_other] using x9) reads aligned rfl rfl
  obtain ⟨clear, cc⟩ := cb.addAt (j := (29 : SiteIndex)) entry .x19 .zero 0 0 rfl rfl rfl
  have bytes : mappedBytes (view p a) (countAddress s) 8 = BitVec.ofNat 64 (count p s s) :=
    count_word entry (KnownTable.same table rfl)
  refine ⟨_, _, ((run.append branchRun).append read).append clear,
    ⟨cc, spills.same rfl, KnownTable.same table rfl, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using x9
  · simpa [prepared, Gpr.read, Gpr.write, jumpTo, writeAdvance, read_put_other] using x18
  · simp [Gpr.write, writeAdvance, read_put_other, read_put]
  · change _ = some (BitVec.ofNat 64 (count p s s))
    simp [Gpr.write, writeAdvance, prepared, read_put_other, read_put]
    exact bytes

  · simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero]
    omega

end Discv5.CandidateInsert.RISCV64
