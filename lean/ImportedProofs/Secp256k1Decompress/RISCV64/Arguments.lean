import ImportedProofs.Secp256k1Decompress.RISCV64.Frame

namespace Discv5.Imported.Secp256k1Decompress.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Memory reg_zero)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def moveArguments : List Op :=
  [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2,
   scalar (.add 10 0 2) 2, scalar (.add 11 0 9) 2]

def liftCall : Op := .core (.core (.core (.core (.jal 1 0x193c#64))))
def reject : Op := scalar (.branch .ne 10 0 0x21e#64) 4
def affineArguments : List Op := [scalar (.addi 10 2 96#64) 2, scalar (.add 11 0 2) 2]
def affineCall : Op := .core (.core (.core (.core (.jal 1 0x21f0#64))))

private theorem regWithMemory (s : CPU) (p : Addr) (m : Memory) (r : Reg) :
    (CPU.mk p s.regs m).reg r = s.reg r := rfl

set_option linter.unusedSimpArgs false

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
theorem child_sites :
    (instructions.drop 14 |>.take 4).mapM decodeChunk = some moveArguments ∧
    decodeAt 0x24 = some liftCall ∧ decodeAt 0x28 = some reject ∧
    (instructions.drop 20 |>.take 2).mapM decodeChunk = some affineArguments ∧
    decodeAt 0x30 = some affineCall := by decide +kernel

structure LiftArguments (s t : CPU) : Prop where
  pc : t.pc = s.pc + 0x1944#64
  lr : t.reg 1 = s.pc + 12#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 10 = s.reg 2
  input : t.reg 11 = s.reg 10
  savedOutput : t.reg 18 = s.reg 11
  memory : t.mem = s.mem

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem lift_effect (s : CPU) : LiftArguments s (run (moveArguments ++ [liftCall]) s) := by
  constructor <;> simp (config := {decide := true}) [moveArguments, liftCall, run, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, regWithMemory, Crypto.RISCV64.reg_put,
    show s.reg 0#5 = 0#64 from reg_zero s,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_put, BitVec.add_assoc]

structure AffineArguments (s t : CPU) : Prop where
  pc : t.pc = s.pc + 0x21f4#64
  lr : t.reg 1 = s.pc + 8#64
  stack : t.reg 2 = s.reg 2
  output : t.reg 10 = s.reg 2 + 96#64
  input : t.reg 11 = s.reg 2
  savedOutput : t.reg 18 = s.reg 18
  memory : t.mem = s.mem

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem affine_effect (s : CPU) : AffineArguments s (run (affineArguments ++ [affineCall]) s) := by
  constructor <;> simp (config := {decide := true}) [affineArguments, affineCall, run, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, regWithMemory, Crypto.RISCV64.reg_put,
    show s.reg 0#5 = 0#64 from reg_zero s,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_put, BitVec.add_assoc]

theorem reject_effect (s : CPU) : let t := reject.step s
    t.pc = s.pc + (if s.reg 10 = 0#64 then 4#64 else 0x21e#64) ∧ t.regs = s.regs ∧ t.mem = s.mem := by
  by_cases accepted : s.reg 10#5 = 0#64 <;>
    simp [reject, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance,
      show s.reg 0#5 = 0#64 from reg_zero s, accepted]

end Discv5.Imported.Secp256k1Decompress.RISCV64
