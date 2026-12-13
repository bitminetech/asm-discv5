import ImportedProofs.Secp256k1PointMul.RISCV64.Geometry

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64 (aesCall aes_call_effect)

abbrev scalarOp := Crypto.X25519.Invert.RISCV64.scalar

def doubleArguments : List Op := [scalarOp (.add 10 0 2) 2, scalarOp (.add 11 0 2) 2]
def addArguments : List Op := [scalarOp (.addi 10 2 96) 2, scalarOp (.add 11 0 2) 2, scalarOp (.addi 12 2 192) 2]
def doubleJump : Op := .core (aesCall 0x390#64)
def addJump : Op := .core (aesCall 0xb6#64)

def maskCode : List Op :=
  [scalarOp (.srli 5 19 6) 4, scalarOp (.slli 5 5 3) 2, scalarOp (.add 5 5 18) 2,
   scalarOp (.load .double 5 5 0) 4, .shiftRight 5 5 19, scalarOp (.andi 5 5 1) 4,
   .core (.core (.core (.core (.sub 5 0 5)))), scalarOp (.addi 6 0 0) 2]

def selectionCode : List Op :=
  [scalarOp (.add 7 2 6) 4, scalarOp (.load .double 28 7 0) 4, scalarOp (.load .double 29 7 96) 4,
   scalarOp (.xor 29 29 28) 4, scalarOp (.and 29 29 5) 4, scalarOp (.xor 28 28 29) 4,
   scalarOp (.store .double 28 7 0) 4, scalarOp (.addi 6 6 8) 2, scalarOp (.addi 30 0 96) 4,
   scalarOp (.branch .ltu 6 30 (-34#64)) 4]

def roundLatchCode : List Op :=
  [scalarOp (.addi 19 19 (-1#64)) 2, .core (.branchNonnegative 19 (-84#64))]

theorem double_decodes {base : Addr} :
    checkFragment (familyAt base) .wrapper 0x9c (doubleArguments ++ [doubleJump]) = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0x9c (doubleArguments ++ [doubleJump]) = true)

theorem add_decodes {base : Addr} :
    checkFragment (familyAt base) .wrapper 0xa4 (addArguments ++ [addJump]) = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0xa4 (addArguments ++ [addJump]) = true)

theorem mask_decodes {base : Addr} :
    checkFragment (familyAt base) .wrapper 0xae maskCode = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0xae maskCode = true)

theorem selection_decodes {base : Addr} :
    checkFragment (familyAt base) .wrapper 0xc8 selectionCode = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0xc8 selectionCode = true)

theorem round_latch_decodes {base : Addr} :
    checkFragment (familyAt base) .wrapper 0xee roundLatchCode = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0xee roundLatchCode = true)

private theorem advance_put (s : CPU) (r : Crypto.RISCV64.Reg) (v : Addr) (n : Nat) :
    (s.put r v).advance n = (s.advance n).put r v := rfl

private theorem advance_sum (s : CPU) (m n : Nat) : (s.advance m).advance n = s.advance (m + n) := by
  simp [CPU.advance, BitVec.ofNat_add, BitVec.add_assoc]

theorem double_arguments_effect (s : CPU) :
    execute doubleArguments s = ((s.advance 4).put 10 (s.reg 2)).put 11 (s.reg 2) := by
  simp (config := {decide := true}) [doubleArguments, execute, scalarOp, Crypto.X25519.Invert.RISCV64.scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, advance_put, advance_sum, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance]
  rw [show s.reg 0#5 = 0#64 from rfl, BitVec.zero_add]

theorem add_arguments_effect (s : CPU) :
    execute addArguments s =
      (((s.advance 6).put 10 (s.reg 2 + 96#64)).put 11 (s.reg 2)).put 12 (s.reg 2 + 192#64) := by
  simp (config := {decide := true}) [addArguments, execute, scalarOp, Crypto.X25519.Invert.RISCV64.scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, advance_put, advance_sum, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance]

theorem double_jump_effect {base : Addr} {s : CPU} (pc : s.pc = base + 0xa0#64) :
    doubleJump.step s = { s.put 1 (base + 0xa4#64) with pc := doubleBase base } := by
  change (aesCall _).step s = _
  rw [aes_call_effect, pc]
  simp only [BitVec.add_assoc]
  rfl

theorem add_jump_effect {base : Addr} {s : CPU} (pc : s.pc = base + 0xaa#64) :
    addJump.step s = { s.put 1 (base + 0xae#64) with pc := addBase base } := by
  change (aesCall _).step s = _
  rw [aes_call_effect, pc]
  simp only [BitVec.add_assoc]
  rfl

end Discv5.Imported.Secp256k1PointMul.RISCV64
