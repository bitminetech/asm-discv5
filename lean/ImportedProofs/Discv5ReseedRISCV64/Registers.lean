import ImportedProofs.Discv5ReseedRISCV64.Prefix

namespace Discv5.Reseed.RISCV64
open Crypto.RISCV64 Crypto.RISCV64.SailPort

set_option maxRecDepth 12000
set_option maxHeartbeats 4500000
attribute [local irreducible] saveOps headerOps keyOps copyArgs

theorem reg_save (s : CPU) (r : Reg) : (run saveOps s).reg r = (s.put 2 (frame s)).reg r := by
  have same := congrArg (fun t : CPU => t.reg r) (save_effect s)
  exact same

theorem reg_key (s : CPU) (r : Reg) (nonzero : r ≠ 0) (scratch : r ≠ 5) :
    (run keyOps s).reg r = s.reg r := by
  have one (s : CPU) (i : Nat) : (copyWord s i).reg r = s.reg r := by
    change (s.put 5 _).reg r = _
    simp only [reg_put, if_neg nonzero, if_neg scratch]
  have each (offsets : List Nat) (s : CPU) : (offsets.foldl copyWord s).reg r = s.reg r := by
    induction offsets generalizing s with
    | nil => rfl
    | cons off tail ih => exact (ih (copyWord s off)).trans (one s off)
  exact (congrArg (fun t : CPU => t.reg r) (key_effect s)).trans (each _ _)

theorem reg_copyArgs (s : CPU) (r : Reg) :
    (run copyArgs s).reg r = ((s.put 10 (s.reg 2 + 168)).put 12 32).reg r := by
  have same := congrArg (fun t : CPU => t.reg r) (copy_args s)
  exact same

set_option linter.unusedSimpArgs false in
theorem prefix_registers (s : CPU) :
    (prefixState s).reg 2 = frame s ∧
    (prefixState s).reg 9 = s.reg 10 ∧
    (prefixState s).reg 10 = copyOutput s ∧
    (prefixState s).reg 11 = s.reg 11 ∧ (prefixState s).reg 12 = 32#64 := by
  unfold prefixState
  rw [prefix_opcodes, run_append (saveOps ++ headerOps ++ keyOps) copyArgs,
    run_append (saveOps ++ headerOps) keyOps, run_append saveOps headerOps]
  simp (config := {decide := true}) only [reg_copyArgs, reg_put, if_true, if_false,
    reg_key _ 2 (by decide) (by decide), reg_key _ 9 (by decide) (by decide),
    reg_key _ 11 (by decide) (by decide),
    header_registers, reg_save, copyOutput]
  exact ⟨trivial,trivial,rfl,trivial⟩

theorem prefix_permissions_unchanged (s : CPU) : SamePermission s (prefixState s) := by
  intro p
  have runSame (l : List Instruction) (s : CPU) : s.mem.perm p = (run l s).mem.perm p := by
    induction l generalizing s with
    | nil => rfl
    | cons i tail ih => exact (step_keeps_permissions i s p).trans (ih _)
  exact runSame _ _

end Discv5.Reseed.RISCV64
