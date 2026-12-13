import ImportedProofs.Secp256k1PointAffine.RISCV64.ReturnABI
import Proofs.X25519Invert.RISCV64Platform

namespace Discv5.Imported.Secp256k1PointAffine.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Invert.RISCV64 (Op execute)

private theorem execute_keeps (ops : List Op) (s : CPU) (r : Reg)
    (untouched : ∀ op ∈ ops, op.registerTarget ≠ some r) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    exact (ih (op.step s) (fun k h => untouched k (List.mem_cons_of_mem _ h))).trans
      (op.keeps_register s r (untouched op List.mem_cons_self))

set_option maxRecDepth 16000 in
private theorem entry_targets (r : Reg) (publicReg : r = 3#5 ∨ r = 4#5) :
    ∀ op ∈ entry ++ [powerCall], op.registerTarget ≠ some r := by
  rcases publicReg with rfl | rfl <;> decide +kernel

set_option maxRecDepth 16000 in
private theorem leave_targets (r : Reg) (publicReg : r = 3#5 ∨ r = 4#5) :
    ∀ op ∈ leave, op.registerTarget ≠ some r := by
  rcases publicReg with rfl | rfl <;> decide +kernel

theorem powerEntry_platform (s : CPU) (r : Reg) (publicReg : r = 3#5 ∨ r = 4#5) :
    (powerEntry s).reg r = s.reg r := by
  rw [← power_entry_run]
  exact execute_keeps (entry ++ [powerCall]) s r (entry_targets r publicReg)

theorem finished_platform (s : CPU) (r : Reg) (publicReg : r = 3#5 ∨ r = 4#5) :
    (finished s).reg r = s.reg r :=
  execute_keeps leave s r (leave_targets r publicReg)

end Discv5.Imported.Secp256k1PointAffine.RISCV64
