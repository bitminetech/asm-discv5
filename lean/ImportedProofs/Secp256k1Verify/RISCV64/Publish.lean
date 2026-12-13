import ImportedProofs.Secp256k1Verify.RISCV64.SignatureCompare

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero)
open Crypto.P256.ModAdd.RISCV64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.P256.ModPow.RISCV64 (run)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

def clearResult : Op := scalar (.addi 21 0 0) 2
def publish : List Op := [scalar (.store .double 21 20 0) 4, scalar (.addi 10 0 0) 2]

def storeScalar (off : Addr) : List Op :=
  [scalar (.store .double 14 2 off) 4, scalar (.store .double 15 2 (off + 8#64)) 4,
    scalar (.store .double 16 2 (off + 16#64)) 4, scalar (.store .double 17 2 (off + 24#64)) 4]

theorem publish_sites :
    checkFragment (images 0) .verify 0x54 [clearResult] = true ∧
    checkFragment (images 0) .verify 0x70e publish = true ∧
    checkFragment (images 0) .verify 0x1d6 (storeScalar 0x220) = true ∧
    checkFragment (images 0) .verify 0x36e (storeScalar 0x240) = true ∧
    checkFragment (images 0) .verify 0x52c (storeScalar 0x260) = true := by decide +kernel

structure StoredScalar (off : Addr) (s t : CPU) : Prop where
  memory : t.mem = writeLimbs s.mem (s.reg 2 + off) (comparisonWords s)
  registers : t.regs = s.regs
  pc : t.pc = s.pc + 16#64

set_option linter.unusedSimpArgs false in
theorem store_scalar_effect (s : CPU) (off : Addr) : StoredScalar off s (run (storeScalar off) s) := by
  constructor <;> simp [storeScalar, run, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, writeLimbs, writeWords, wordAt, comparisonWords, BitVec.add_assoc,
    CPU.advance, CPU.write, CPU.reg, BitVec.ofNat_eq_ofNat, BitVec.add_zero]

structure Published (s t : CPU) : Prop where
  memory : t.mem = s.mem.write64 (s.reg 20) (s.reg 21)
  value : t.reg 10 = 0#64
  saved : ∀ r : Reg, r ≠ 10#5 → t.reg r = s.reg r
  pc : t.pc = s.pc + 6#64

set_option linter.unusedSimpArgs false in
theorem publish_effect (s : CPU) : Published s (run publish s) := by
  constructor
  all_goals try intro r away
  all_goals simp (config := {decide := true}) [publish, run, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store, show s.reg 0#5 = 0#64 from reg_zero s, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_put, BitVec.add_assoc, *]
  intro h
  simpa [h] using (reg_zero s).symm

set_option linter.unusedSimpArgs false in
theorem clear_effect (s : CPU) :
    let t := clearResult.step s
    t.reg 21 = 0#64 ∧ t.mem = s.mem ∧ t.pc = s.pc + 2#64 := by
  simp (config := {decide := true}) [clearResult, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, show s.reg 0#5 = 0#64 from reg_zero s, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance, Crypto.RISCV64.pc_put]

end Discv5.Imported.Secp256k1Verify.RISCV64
