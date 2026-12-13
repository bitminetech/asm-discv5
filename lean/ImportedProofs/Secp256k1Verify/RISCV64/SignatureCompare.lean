import ImportedProofs.Secp256k1Verify.RISCV64.LoadBE
import Proofs.ModularAdd.RISCVEffects
import Proofs.KzgFrFromBytes.Compare

namespace Discv5.Imported.Secp256k1Verify.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.P256.ModPow.RISCV64 (run)
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord single_borrow sub_lo borrow_after_sub)
open Crypto.Kzg.FrFromBytes (borrow_limbs)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 16000
set_option maxHeartbeats 8500000

def compareWord (dst lhs rhs : Reg) : Op :=
  .core (.core (.sltu dst lhs rhs))

def compareFirst : List Op :=
  [scalar (.load .double 6 25 0) 4, compareWord 5 14 6]

def compareNext (reg : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 6 25 off) 4, compareWord 7 reg 6,
   .core (.core (.core (.core (.sub 28 reg 6)))), compareWord 28 28 5, scalar (.or 5 7 28) 4]

def compareModulus : List Op :=
  compareFirst ++ compareNext 15 8 ++ compareNext 16 16 ++ compareNext 17 24

def compareHalfFirst : List Op :=
  [scalar (.load .double 6 30 0) 4, compareWord 5 6 14]

def compareHalfNext (reg : Reg) (off : Addr) : List Op :=
  [scalar (.load .double 6 30 off) 4, compareWord 7 6 reg,
   .core (.core (.core (.core (.sub 28 6 reg)))), compareWord 28 28 5, scalar (.or 5 7 28) 4]

def compareHalfOrder : List Op :=
  compareHalfFirst ++ compareHalfNext 15 8 ++ compareHalfNext 16 16 ++ compareHalfNext 17 24

def branchBadR : Op := scalar (.branch .eq 5 0 0x53c) 4
def branchBadS : Op := scalar (.branch .ne 5 0 0x3a4) 4

theorem comparison_sites :
    checkFragment (images 0) .verify 0x18e (compareModulus ++ [branchBadR]) = true ∧
    checkFragment (images 0) .verify 0x326 (compareHalfOrder ++ [branchBadS]) = true := by
  decide +kernel

def comparisonWords (s : CPU) : Words :=
  ⟨s.reg 14, s.reg 15, s.reg 16, s.reg 17⟩

def modulusWordsAt (s : CPU) : Words :=
  ⟨s.mem.read64 (s.reg 25), s.mem.read64 (s.reg 25 + 8#64),
   s.mem.read64 (s.reg 25 + 16#64), s.mem.read64 (s.reg 25 + 24#64)⟩

structure Comparison (s t : CPU) : Prop where
  borrow : t.reg 5 = flagWord (subLimbs (comparisonWords s) (modulusWordsAt s)).2
  memory : t.mem = s.mem
  words : comparisonWords t = comparisonWords s
  modulus : t.reg 25 = s.reg 25
  stack : t.reg 2 = s.reg 2
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9
  pc : t.pc = s.pc + 68#64

set_option linter.unusedSimpArgs false in
theorem compare_effect (s : CPU) : Comparison s (run compareModulus s) := by
  constructor <;> simp (config := {decide := true}) [compareModulus, compareFirst, compareNext, run,
    compareWord, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, comparisonWords, modulusWordsAt,
    subLimbs, BitVec.add_assoc, -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, borrow_after_sub, Bool.not_not]

theorem compare_accept (s : CPU) : (run compareModulus s).reg 5 ≠ 0#64 ↔
    (comparisonWords s).value < (modulusWordsAt s).value := by
  rw [(compare_effect s).borrow, ← borrow_limbs]
  cases (subLimbs (comparisonWords s) (modulusWordsAt s)).2 <;> decide

def halfOrderWordsAt (s : CPU) : Words :=
  ⟨s.mem.read64 (s.reg 30), s.mem.read64 (s.reg 30 + 8#64),
   s.mem.read64 (s.reg 30 + 16#64), s.mem.read64 (s.reg 30 + 24#64)⟩

structure HalfComparison (s t : CPU) : Prop where
  borrow : t.reg 5 = flagWord (subLimbs (halfOrderWordsAt s) (comparisonWords s)).2
  memory : t.mem = s.mem
  words : comparisonWords t = comparisonWords s
  modulus : t.reg 30 = s.reg 30
  stack : t.reg 2 = s.reg 2
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9
  pc : t.pc = s.pc + 68#64

set_option linter.unusedSimpArgs false in
theorem compare_half_effect (s : CPU) : HalfComparison s (run compareHalfOrder s) := by
  constructor <;> simp (config := {decide := true}) [compareHalfOrder, compareHalfFirst, compareHalfNext, run,
    compareWord, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, comparisonWords, halfOrderWordsAt,
    subLimbs, BitVec.add_assoc, -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, borrow_after_sub, Bool.not_not]

theorem compare_half_reject (s : CPU) : (run compareHalfOrder s).reg 5 ≠ 0#64 ↔
    (halfOrderWordsAt s).value < (comparisonWords s).value := by
  rw [(compare_half_effect s).borrow, ← borrow_limbs]
  cases (subLimbs (halfOrderWordsAt s) (comparisonWords s)).2 <;> decide

end Discv5.Imported.Secp256k1Verify.RISCV64
