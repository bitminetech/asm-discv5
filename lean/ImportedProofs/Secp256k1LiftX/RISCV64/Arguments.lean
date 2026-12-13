import ImportedProofs.Secp256k1LiftX.RISCV64.Linked

namespace Discv5.Imported.Secp256k1LiftX.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

structure Captured (s t : CPU) : Prop where
  pc : t.pc = s.pc + 14#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 9 = s.reg 10
  input : t.reg 18 = s.reg 11
  modulus : t.reg 27 = s.pc + 0x104c#64
  status : t.reg 10 = 5#64
  memory : t.mem = s.mem

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem setup_effect (s : CPU) : Captured s (run setup s) := by
  constructor <;> simp (config := {decide := true}) [setup, run, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_put, BitVec.add_assoc]
  exact Crypto.RISCV64.reg_zero s

end Discv5.Imported.Secp256k1LiftX.RISCV64
