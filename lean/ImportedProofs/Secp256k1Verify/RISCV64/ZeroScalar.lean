import ImportedProofs.Secp256k1Verify.RISCV64.LoadBE

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Reg reg_zero)
open Crypto.P256.ModAdd (Words)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.P256.ModPow.RISCV64 (run)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

def scalarWords (s : CPU) : Words := ⟨s.reg 14, s.reg 15, s.reg 16, s.reg 17⟩

def joinWords : List Op :=
  [scalar (.or 5 14 15) 4, scalar (.or 5 5 16) 4, scalar (.or 5 5 17) 4]

def rejectZero (delta : Addr) : Op := scalar (.branch .eq 5 0 delta) 4

theorem scalar_zero_sites :
    checkFragment (images 0) .verify 0x17e (joinWords ++ [rejectZero 0x584]) = true ∧
    checkFragment (images 0) .verify 0x30e (joinWords ++ [rejectZero 0x3f4]) = true := by
  decide +kernel

private theorem zero_words (w : Words) :
    ((w.low ||| w.midLow) ||| w.midHigh) ||| w.high = 0#64 ↔ w.value = 0 := by
  simp only [BitVec.or_eq_zero_iff]
  constructor
  · rintro ⟨⟨⟨a,b⟩,c⟩,d⟩
    simp [Words.value, a,b,c,d]
  · intro h
    unfold Words.value at h
    simp only [Crypto.P256.ModAdd.B] at h
    have first : w.low.toNat = 0 := by omega
    have second : w.midLow.toNat = 0 := by omega
    have third : w.midHigh.toNat = 0 := by omega
    have fourth : w.high.toNat = 0 := by omega
    exact ⟨⟨⟨BitVec.eq_of_toNat_eq first, BitVec.eq_of_toNat_eq second⟩,
      BitVec.eq_of_toNat_eq third⟩, BitVec.eq_of_toNat_eq fourth⟩

structure ZeroTest (s t : CPU) : Prop where
  zero : t.reg 5 = 0#64 ↔ (scalarWords s).value = 0
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 12#64
  registers : ∀ r : Reg, r ≠ 5#5 → t.reg r = s.reg r

theorem test_effect (s : CPU) : ZeroTest s (run joinWords s) := by
  have result : (run joinWords s).reg 5 =
      ((s.reg 14 ||| s.reg 15) ||| s.reg 16) ||| s.reg 17 := by
    simp (config := {decide := true}) [joinWords, run, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
  refine ⟨?_, rfl, ?_, ?_⟩
  · rw [result]
    exact zero_words (scalarWords s)
  · change ((s.pc + 4#64) + 4#64) + 4#64 = s.pc + 12#64
    simp only [BitVec.add_assoc]
    rfl
  · intro r away
    by_cases zero : r = 0#5 <;>
      simp [joinWords, run, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, away, zero]
    exact (reg_zero s).symm

theorem rejectZero_effect (s : CPU) (delta : Addr) :
    let t := (rejectZero delta).step s
    t.pc = s.pc + (if s.reg 5 = 0#64 then delta else 4#64) ∧
      t.regs = s.regs ∧ t.mem = s.mem := by
  by_cases zero : s.reg 5#5 = 0#64 <;>
    simp [rejectZero, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Branch.taken, Crypto.RISCV64.CPU.advance, show s.reg 0#5 = 0#64 from reg_zero s, zero]

end Discv5.Imported.Secp256k1Verify.RISCV64
