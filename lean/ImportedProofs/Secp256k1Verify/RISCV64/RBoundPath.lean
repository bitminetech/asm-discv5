import ImportedProofs.Secp256k1Verify.RISCV64.RZeroPath
import ImportedProofs.Secp256k1Verify.RISCV64.SignatureGate

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero)
open Crypto.RISCV64.Linked (Replay checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op observations)
open Crypto.P256.ModPow.RISCV64 (Readable run)
open Discv5.Imported.Secp256k1PointAffine.RISCV64 (Readable.replay)

set_option maxRecDepth 18000
set_option maxHeartbeats 600000

def rBoundGate : List Op := compareModulus ++ [branchBadR]

structure RBoundChecked (s u v : CPU) : Prop where
  pc : v.pc = s.pc + (if (comparisonWords u).value < (modulusWordsAt u).value then 0x1d6#64 else 0x70e#64)
  registers : ∀ r : Reg, r ≠ 5#5 → r ≠ 6#5 → r ≠ 7#5 → r ≠ 28#5 → v.reg r = u.reg r
  memory : v.mem = u.mem

private theorem compare_keeps (s : CPU) (r : Reg) (a : r ≠ 5#5) (b : r ≠ 6#5) (c : r ≠ 7#5) (d : r ≠ 28#5) :
    (run compareModulus s).reg r = s.reg r := by
  have targets : compareModulus.all (fun op => match op.registerTarget with
      | none => true
      | some reg => ([5#5, 6#5, 7#5, 28#5] : List Reg).contains reg) = true := by decide +kernel
  have keeps (ops : List Op) (u : CPU) (h : ∀ p ∈ ops, p.registerTarget ≠ some r) :
      (run ops u).reg r = u.reg r := by
    induction ops generalizing u with
    | nil => rfl
    | cons op tail ih =>
      exact (ih (op.step u) (fun p here => h p (List.mem_cons_of_mem _ here))).trans
        (op.keeps_register u r (h op List.mem_cons_self))
  apply keeps _ _ _
  intro op member targeting
  have verified := List.all_eq_true.mp targets op member
  rw [targeting] at verified
  simp [a, b, c, d] at verified

set_option linter.unusedSimpArgs false in
private theorem r_bound_reads (s : CPU) : dataEvents rBoundGate s = boundReads (s.reg 25) := by
  have append (a b : List Op) (x : CPU) : dataEvents (a ++ b) x = dataEvents a x ++ dataEvents b (run a x) := by
    induction a generalizing x with
    | nil => rfl
    | cons i tail ih =>
      simp only [List.cons_append, dataEvents, ih, List.append_assoc]
      rfl
  rw [rBoundGate, append, order_reads]
  rfl

private theorem gate_keeps (u : CPU) (r : Reg) (a : r ≠ 5#5) (b : r ≠ 6#5) (c : r ≠ 7#5) (d : r ≠ 28#5) :
    (run rBoundGate u).reg r = u.reg r := by
  have gate (q : CPU) : (branchBadR.step q).reg r = q.reg r :=
    branchBadR.keeps_register q r (by change none ≠ some r; simp)
  have runGate : run rBoundGate u = branchBadR.step (run compareModulus u) := by
    simp [rBoundGate, run, List.foldl_append]
  rw [runGate, gate]
  exact compare_keeps u r a b c d

theorem Entry.check_r_bound {s u : CPU} {pre : List (List Access)} (h : Entry s)
    (first : Replay (images s.pc) s pre u) (pc : u.pc = s.pc + 0x18e#64)
    (ptr : u.reg 25 = s.pc + 0x1820#64) :
    Replay (images s.pc) u (observations rBoundGate u) (run rBoundGate u) ∧
      RBoundChecked s u (run rBoundGate u) := by
  let tested := run compareModulus u
  let branched := branchBadR.step tested
  have test := compare_effect u
  have accept : tested.reg 5#5 ≠ 0#64 ↔ (comparisonWords u).value < (modulusWordsAt u).value := compare_accept u
  obtain ⟨pc', _, mem⟩ := branch_r_effect tested
  have runGate : run rBoundGate u = branched := by simp [rBoundGate, run, List.foldl_append, tested, branched]
  have result : RBoundChecked s u (run rBoundGate u) := by
    refine ⟨?_, gate_keeps u, ?_⟩
    · rw [runGate]
      rw [show branched.pc = _ from pc', test.pc, pc]
      by_cases small : (comparisonWords u).value < (modulusWordsAt u).value
      · have nz := accept.mpr small
        simp [small, nz, BitVec.add_assoc]
      · have z : tested.reg 5#5 = 0#64 := Classical.byContradiction (fun nz => small (accept.mp nz))
        simp [small, z, BitVec.add_assoc]
    · rw [runGate]
      exact mem.trans test.memory
  have code : checkFragment (images s.pc) .verify 0x18e rBoundGate = true := comparison_sites.1
  have data := data_grants (ops := rBoundGate) (s := u) (by
    rw [r_bound_reads, ptr]
    intro access member
    simp only [boundReads, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at member
    obtain ⟨off, atOff, rfl⟩ := member
    let read := Readable.replay h.imageRead first
    rcases atOff with eq | eq | eq | eq <;> subst off
    · simpa [linked, BitVec.add_assoc] using read.window 0x1820 (by decide) (by change _ ≤ 0x1988; decide)
    · simpa [linked, BitVec.add_assoc] using read.window 0x1828 (by decide) (by change _ ≤ 0x1988; decide)
    · simpa [linked, BitVec.add_assoc] using read.window 0x1830 (by decide) (by change _ ≤ 0x1988; decide)
    · simpa [linked, BitVec.add_assoc] using read.window 0x1838 (by decide) (by change _ ≤ 0x1988; decide))
  exact ⟨wrapper_replay code pc (first.keeps_code h.loaded) (first.keeps_exec (h.executable .verify)) data, result⟩

end Discv5.Imported.Secp256k1Verify.RISCV64
