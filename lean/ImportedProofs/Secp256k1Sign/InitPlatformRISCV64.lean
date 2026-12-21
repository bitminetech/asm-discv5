import ImportedProofs.Discv5ReseedRISCV64.WholeSchedule
import ImportedProofs.Secp256k1Sign.RecordChangeProjectionRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64

set_option maxRecDepth 35000
set_option maxHeartbeats 4000000

def preserves (r : Reg) (i : Instruction) : Bool :=
  match i.op with
  | .add d .. | .addw d .. | .and d .. | .or d .. | .xor d ..
  | .addi d .. | .andi d .. | .slli d .. | .srli d .. | .slliw d ..
  | .srliw d .. | .auipc d .. | .load _ d .. => d != r
  | .store .. | .branch .. | .jump .. | .ret => true

theorem step_keeps (s : CPU) (r : Reg) (i : Instruction) (ok : preserves r i) :
    (i.step s).reg r = s.reg r := by
  rcases i with ⟨op,bytes⟩
  by_cases z : r = 0
  · subst r; rfl
  cases op <;> simp [preserves] at ok <;> simp only [Instruction.step,reg_put,if_neg z]
  all_goals first | rfl | (rw [if_neg (by grind)]; rfl) | (split <;> rfl)

theorem block_keeps (s : CPU) (r : Reg) (ops : List Instruction) (ok : ops.all (preserves r)) :
    (run ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op ops ih =>
    rw [List.all_cons,Bool.and_eq_true] at ok
    exact (ih (op.step s) ok.2).trans (step_keeps s r op ok.1)

end Discv5.Init.RISCV64
