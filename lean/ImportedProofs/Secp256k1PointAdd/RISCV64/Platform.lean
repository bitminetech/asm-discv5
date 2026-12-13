import ImportedProofs.Secp256k1PointAdd.RISCV64.Sequence
import ImportedProofs.Secp256k1PointAdd.RISCV64.Exit
import Proofs.X25519Invert.RISCV64Platform

namespace Discv5.Imported.Secp256k1PointAdd.RISCV64

open Secp256k1PointDouble (Point FieldElement prime montgomeryPoint montgomeryDecode
  prime_positive prime_le_radix residue_reduced b3_reduced b3_decodes montgomery_residue Valid)

open Crypto.RISCV64 (CPU Reg)
open Crypto.X25519.Invert.RISCV64 (Op execute)

private theorem execute_keeps (ops : List Op) (s : CPU) (r : Reg)
    (untouched : ∀ op ∈ ops, op.registerTarget ≠ some r) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    exact (ih (op.step s) (fun k h => untouched k (List.mem_cons_of_mem _ h))).trans
      (op.keeps_register s r (untouched op List.mem_cons_self))

set_option maxRecDepth 34000 in
theorem platform_child (op : Operation) (s : CPU) (r : Reg) (known : r = 3#5 ∨ r = 4#5) :
    (execute (childCode op) s).reg r = s.reg r := by
  apply execute_keeps
  rcases known with rfl | rfl <;> cases op <;> decide +kernel

theorem platform_stage {base s stage off} (hit : (stage, off) ∈ stageSites)
    (pc : (s : CPU).pc = base + BitVec.ofNat 64 (off - 8))
    (r : Reg) (known : r = 3#5 ∨ r = 4#5) : (stageRun stage off s).reg r = s.reg r := by
  have c := called hit pc
  unfold stageRun
  rw [platform_child _ _ _ known]
  rcases known with rfl | rfl <;> exact c.retained _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem platform_entry (s : CPU) (r : Reg) (known : r = 3#5 ∨ r = 4#5) :
    (enteredAt s).reg r = s.reg r := by
  apply execute_keeps
  rcases known with rfl | rfl <;> decide +kernel

theorem platform_exit (s : CPU) (r : Reg) (known : r = 3#5 ∨ r = 4#5) :
    (finish s).reg r = s.reg r := by
  apply execute_keeps
  rcases known with rfl | rfl <;> decide +kernel

end Discv5.Imported.Secp256k1PointAdd.RISCV64
