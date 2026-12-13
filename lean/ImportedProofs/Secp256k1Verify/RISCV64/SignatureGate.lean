import ImportedProofs.Secp256k1Verify.RISCV64.SignatureCompare
import ImportedProofs.Secp256k1Verify.RISCV64.ZeroScalar
import ImportedProofs.Secp256k1Verify.RISCV64.ScalarGrants

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.P256.ModAdd (Words)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

def halfOrderAddress : List Op := [scalar (.auipc 30 0x1000) 4, scalar (.addi 30 30 0x64a) 4]

theorem half_order_site : checkFragment (images 0) .verify 0x31e halfOrderAddress = true := by decide +kernel

set_option linter.unusedSimpArgs false in
theorem half_order_effect (s : CPU) :
    let t := run halfOrderAddress s
    t.reg 30 = s.pc + 0x164a#64 ∧ t.mem = s.mem ∧ t.pc = s.pc + 8#64 ∧
      (∀ r : Reg, r ≠ 30#5 → t.reg r = s.reg r) := by
  refine ⟨?_, rfl, ?_, ?_⟩
  · simp [halfOrderAddress, run, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, BitVec.add_assoc]
  · change s.pc + 4#64 + 4#64 = s.pc + 8#64
    rw [BitVec.add_assoc]
    rfl
  · intro r away
    by_cases zero : r = 0#5 <;>
      simp [halfOrderAddress, run, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
        Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, away, zero]
    exact (reg_zero s).symm

theorem branch_r_effect (s : CPU) :
    let t := branchBadR.step s
    t.pc = s.pc + (if s.reg 5 = 0#64 then 0x53c#64 else 4#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem := rejectZero_effect s _

theorem branch_s_effect (s : CPU) :
    let t := branchBadS.step s
    t.pc = s.pc + (if s.reg 5 = 0#64 then 4#64 else 0x3a4#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem := by
  by_cases zero : s.reg 5#5 = 0#64 <;>
    simp [branchBadS, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance,
      show s.reg 0#5 = 0#64 from reg_zero s, zero]

end Discv5.Imported.Secp256k1Verify.RISCV64
