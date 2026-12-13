import ImportedProofs.Secp256k1Verify.RISCV64.Reduce
import Proofs.P256PointLoad.ARMFinish

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.P256.PointLoad.ARM64 (differenceMask mask_zero)

set_option maxRecDepth 17000
set_option maxHeartbeats 9000000

def loadAffineX : List Op :=
  [scalar (.load .double 14 2 480) 2, scalar (.load .double 15 2 488) 2,
    scalar (.load .double 16 2 496) 2, scalar (.load .double 17 2 504) 2]

def xorSlot (dst : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 5 2 off) 4, scalar (.xor dst dst 5) 4]

def comparePoint : List Op :=
  xorSlot 14 544 ++ xorSlot 15 552 ++ xorSlot 16 560 ++ xorSlot 17 568 ++
    [scalar (.or 14 14 15) 2, scalar (.or 16 16 17) 4, scalar (.or 14 14 16) 4]

def setResult : Op := .core (.setIfZero 21 14)

theorem decision_sites :
    checkFragment (images 0) .verify 0x652 loadAffineX = true ∧
    checkFragment (images 0) .verify 0x6e0 (comparePoint ++ [setResult]) = true := by decide +kernel

set_option linter.unusedSimpArgs false in
theorem affine_x_effect (s : CPU) :
    let t := run loadAffineX s
    comparisonWords t = readLimbs s.mem (s.reg 2 + 480#64) ∧
      t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 20 = s.reg 20 ∧ t.reg 25 = s.reg 25 ∧
      t.pc = s.pc + 8#64 := by
  simp (config := {decide := true}) [loadAffineX, run, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    comparisonWords, readLimbs, BitVec.add_assoc, BitVec.reduceAdd]

structure ComparedPoint (s t : CPU) : Prop where
  mask : t.reg 14 = differenceMask (comparisonWords s) (readLimbs s.mem (s.reg 2 + 544#64))
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  output : t.reg 20 = s.reg 20
  pc : t.pc = s.pc + 42#64

set_option linter.unusedSimpArgs false in
theorem compare_point (s : CPU) : ComparedPoint s (run comparePoint s) := by
  constructor <;>
    simp (config := {decide := true}) [comparePoint, xorSlot, run, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      comparisonWords, readLimbs, differenceMask, BitVec.add_assoc, BitVec.reduceAdd,
      -BitVec.toNat_or, -BitVec.toNat_xor, -BitVec.toNat_ofNat]

set_option linter.unusedSimpArgs false in
theorem set_result (s : CPU) :
    let t := setResult.step s
    t.reg 21 = (if s.reg 14 = 0#64 then 1#64 else 0#64) ∧
      t.reg 20 = s.reg 20 ∧ t.reg 2 = s.reg 2 ∧ t.mem = s.mem ∧ t.pc = s.pc + 4#64 := by
  simp (config := {decide := true}) [setResult, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_put]

end Discv5.Imported.Secp256k1Verify.RISCV64
