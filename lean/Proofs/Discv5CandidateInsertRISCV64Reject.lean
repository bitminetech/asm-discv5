import Proofs.Discv5CandidateInsertRISCV64Compare
import Proofs.Discv5CandidateInsertRISCV64Control
import Proofs.Discv5CandidateInsertRISCV64Return

namespace Discv5.CandidateInsert.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Discv5.Baseline Discv5.RISCV64.LinuxRAM
open Discv5.LogDistance.RISCV64 (Machine link)
open Discv5.Bucket.RISCV64 (Placement view savedGpr)

set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false

theorem rejected_exit {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (cursor : Cursor p s base 72 t) (spills : SpillIntact p s t) :
    ∃ trace u, Replay base (link s) t trace u ∧ Frame p s u ∧
      u.regs.get? .PC = some (link s) ∧ u.regs.get? .x10 = some 0 ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr u i = savedGpr s i) ∧ u.mem = t.mem := by
  let z := writeAdvance base 72 t .x10 (0#64 + (0#12).signExtend 64) (sitePC base 73)
  obtain ⟨zero, state⟩ :=
    cursor.addAt (j := (73 : SiteIndex)) entry .x10 .zero 0 0 rfl rfl rfl
  have argument : z.regs.get? .x10 = some 0 := by
    unfold z writeAdvance Gpr.write
    rw [read_put_other _ _ _ _ (by decide), read_put]
    rfl
  obtain ⟨trace, u, run, frame, pc, returnValue, sp, saved, mem⟩ :=
    exit_candidate_insert entry state.frame state.pc state.stack (spills.same (rfl : z.mem = t.mem))
  exact ⟨_, u, zero.append run, frame, pc, returnValue.trans argument, sp, saved, mem⟩

theorem reject_local {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (checked : Checked)
    (self : identifier (view p s) (localId p s) = identifier (view p s) (node s)) :
    ∃ trace u, Replay base (link s) s trace u ∧ Frame p s u ∧
      u.regs.get? .PC = some (link s) ∧ u.regs.get? .x10 = some 0 ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr u i = savedGpr s i) ∧
      u.mem = (spillMemory p s 13).mem := by
  obtain ⟨first, t, run, cursor, _, _, ret, mem, _⟩ := compare_call entry checked
  rw [if_pos self] at ret
  have known : Gpr.x10.read (prepared base 22 t) = some 1 :=
    (read_put_other _ _ _ _ (by decide)).trans ret
  obtain ⟨branchRun, branchDone⟩ :=
    cursor.branchAt (j := (72 : SiteIndex)) entry .x10 1 false true 150 known rfl rfl rfl
  have intact : SpillIntact p s (jumpTo t (sitePC base 72)) := by
    intro a _
    exact congrArg (fun memory => memory[(p.physical a).toNat]?) mem
  obtain ⟨last, u, exit, frame, pc, result, sp, saved, unmoved⟩ := rejected_exit entry branchDone intact
  exact ⟨_, u, (run.append branchRun).append exit, frame, pc, result, sp, saved, unmoved.trans mem⟩


theorem rejected_exit_count {p : Placement} {s t : Machine} {base : Address} (entry : Entry p s base)
    (cursor : Cursor p s base 72 t) (spills : SpillIntact p s t) :
    ∃ trace u, Replay base (link s) t trace u ∧ Frame p s u ∧
      u.regs.get? .PC = some (link s) ∧ u.regs.get? .x10 = some 0 ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr u i = savedGpr s i) ∧ u.mem = t.mem ∧ trace.length = 16 := by
  let z := writeAdvance base 72 t .x10 (0#64 + (0#12).signExtend 64) (sitePC base 73)
  obtain ⟨zero, state⟩ :=
    cursor.addAt (j := (73 : SiteIndex)) entry .x10 .zero 0 0 rfl rfl rfl
  have argument : z.regs.get? .x10 = some 0 := by
    unfold z writeAdvance Gpr.write
    rw [read_put_other _ _ _ _ (by decide), read_put]
    rfl
  obtain ⟨trace, u, run, frame, pc, returnValue, sp, saved, mem, traceLength⟩ :=
    exit_candidate_insert_count entry state.frame state.pc state.stack (spills.same (rfl : z.mem = t.mem))
  refine ⟨_, u, zero.append run, frame, pc, returnValue.trans argument, sp, saved, mem, ?_⟩

  simp [List.length_append, traceLength]


theorem reject_local_bound {p : Placement} {s : Machine} {base : Address} (entry : Entry p s base)
    (checked : Checked)
    (self : identifier (view p s) (localId p s) = identifier (view p s) (node s)) :
    ∃ trace u, Replay base (link s) s trace u ∧ Frame p s u ∧
      u.regs.get? .PC = some (link s) ∧ u.regs.get? .x10 = some 0 ∧
      u.regs.get? .x2 = s.regs.get? .x2 ∧ (∀ i < 13, savedGpr u i = savedGpr s i) ∧
      u.mem = (spillMemory p s 13).mem ∧ trace.length ≤ 331 := by
  obtain ⟨first, t, run, cursor, _, _, ret, mem, _, prefixBound⟩ := compare_call_bound entry checked
  rw [if_pos self] at ret
  have known : Gpr.x10.read (prepared base 22 t) = some 1 :=
    (read_put_other _ _ _ _ (by decide)).trans ret
  obtain ⟨branchRun, branchDone⟩ :=
    cursor.branchAt (j := (72 : SiteIndex)) entry .x10 1 false true 150 known rfl rfl rfl
  have intact : SpillIntact p s (jumpTo t (sitePC base 72)) := by
    intro a _
    exact congrArg (fun memory => memory[(p.physical a).toNat]?) mem
  obtain ⟨last, u, exit, frame, pc, result, sp, saved, unmoved, exitLength⟩ := rejected_exit_count entry branchDone intact
  refine ⟨_, u, (run.append branchRun).append exit, frame, pc, result, sp, saved, unmoved.trans mem, ?_⟩

  simp only [List.length_append, List.length_cons, List.length_nil, Nat.add_zero, exitLength]
  omega

end Discv5.CandidateInsert.RISCV64
