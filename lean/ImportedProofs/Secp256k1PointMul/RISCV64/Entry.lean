import ImportedProofs.Secp256k1PointMul.RISCV64.LoopControl
import ImportedProofs.Secp256k1PointDouble.RISCV64.Restore
import ImportedProofs.Secp256k1PointDouble.RISCV64.Entry

namespace Discv5.Imported.Secp256k1PointMul.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op execute copyPrefix)
open Crypto.P256.ModPow.RISCV64 (load store move)

abbrev spillCode := Secp256k1PointDouble.RISCV64.spill

def entrySetup : List Op :=
  [move 9 10, move 18 11, scalarOp (.auipc 27 4096) 4, scalarOp (.addi 27 27 (-648#64)) 4]

def captureCode : List Op := copyPrefix 12 2 0 192 4 2 12

def zeroCode (off : Nat) : List Op :=
  (List.range 4).map fun i => store 0 2 (BitVec.ofNat 64 (off + 8 * i)) 2

def oneCode : List Op := copyPrefix 27 2 40 32 4 2 4

def startCounter : List Op := [scalarOp (.addi 19 0 255#64) 4]

def publish : List Op := copyPrefix 2 9 0 0 2 4 12

abbrev unwind := Secp256k1PointDouble.RISCV64.restore

theorem spill_decodes {base : Addr} : checkFragment (familyAt base) .wrapper 0 spillCode = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0 spillCode = true)

theorem setup_decodes {base : Addr} : checkFragment (familyAt base) .wrapper 0x1c entrySetup = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0x1c entrySetup = true)

theorem capture_decodes {base : Addr} : checkFragment (familyAt base) .wrapper 0x28 captureCode = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0x28 captureCode = true)

theorem initX_decodes {base : Addr} : checkFragment (familyAt base) .wrapper 0x70 (zeroCode 0) = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0x70 (zeroCode 0) = true)

theorem initY_decodes {base : Addr} : checkFragment (familyAt base) .wrapper 0x78 oneCode = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0x78 oneCode = true)

theorem initZ_decodes {base : Addr} : checkFragment (familyAt base) .wrapper 0x90 (zeroCode 64) = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0x90 (zeroCode 64) = true)

theorem counter_decodes {base : Addr} : checkFragment (familyAt base) .wrapper 0x98 startCounter = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0x98 startCounter = true)

theorem publish_decodes {base : Addr} : checkFragment (familyAt base) .wrapper 0xf4 publish = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0xf4 publish = true)

theorem unwind_decodes {base : Addr} : checkFragment (familyAt base) .wrapper 0x13c unwind = true :=
  (by decide +kernel : checkFragment (familyAt 0) .wrapper 0x13c unwind = true)

structure EntryView (s t : CPU) : Prop where
  sp : t.reg 2 = s.reg 2
  source : t.reg 12 = s.reg 12
  scalar : t.reg 18 = s.reg 11
  output : t.reg 9 = s.reg 10
  modulus : t.reg 27 = s.pc + 0xd7c#64
  pc : t.pc = s.pc + 12#64
  memory : t.mem = s.mem

set_option linter.unusedSimpArgs false in
theorem setup_effect (s : CPU) : EntryView s (execute entrySetup s) := by
  constructor <;>
    simp (config := {decide := true}) [entrySetup, execute, move, scalarOp, Crypto.X25519.Invert.RISCV64.scalar,
      Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
      CPU.advance, CPU.reg, CPU.put, Crypto.RISCV64.reg_zero, BitVec.add_assoc]

end Discv5.Imported.Secp256k1PointMul.RISCV64
