import ImportedProofs.Secp256k1ECDH.RISCV64.Code
import ImportedProofs.Secp256k1PublicKey.Validation
import Proofs.P256PointLoad.RISCVCompare

namespace Discv5.Imported.Secp256k1ECDH.RISCV64

open Secp256k1PublicKey
open Secp256k1PublicKey.RISCV64 (Op decodeChunk)
open Crypto.RISCV64 (CPU Reg)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.X25519.Add.RISCV64 (scalar)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord single_borrow sub_lo borrow_after_sub)
open Crypto.Kzg.FrFromBytes (borrow_limbs)
open Crypto.P256.PointLoad.RISCV64 (comparisonWords)
open Crypto.Keccak256 (byteLength)

abbrev BaseOp := Crypto.Poly1305.RISCV64.Op

def orderWordsAt (s : CPU) : Words :=
  ⟨s.mem.read64 (s.reg 30), s.mem.read64 (s.reg 30 + 8#64),
   s.mem.read64 (s.reg 30 + 16#64), s.mem.read64 (s.reg 30 + 24#64)⟩

private def compareNext (reg : Reg) (offset : BitVec 64) : List BaseOp :=
  [scalar (.load .double 6 30 offset) 4, .sltu 7 reg 6,
   .core (.core (.sub 28 reg 6)), .sltu 28 28 5, scalar (.or 5 7 28) 4]

def compareCode : List BaseOp :=
  [scalar (.load .double 6 30 0) 4, .sltu 5 14 6] ++
  compareNext 15 8 ++ compareNext 16 16 ++ compareNext 17 24

def gateCode : List BaseOp :=
  [scalar (.or 29 14 15) 4, scalar (.or 29 29 16) 4, scalar (.or 29 29 17) 4,
   .sltu 29 0 29, scalar (.and 5 5 29) 4, scalar (.addi 10 0 4) 2,
   scalar (.branch .eq 5 0 0x136) 4]

private def wrap (op : BaseOp) : Op := .core (.core (.core op))

theorem validation_code :
    ((instructions.drop 110).take 24).mapM decodeChunk = some ((compareCode ++ gateCode).map wrap) ∧
    byteLength (instructions.take 110) = 0x15c := by decide +kernel

set_option linter.unusedSimpArgs false in
private theorem compare_effect (s : CPU) :
    let t := execute compareCode s
    t.reg 5 = flagWord (subLimbs (comparisonWords s) (orderWordsAt s)).2 ∧
    t.pc = s.pc + 68#64 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧
    comparisonWords t = comparisonWords s := by
  simp (config := {decide := true}) [compareCode, compareNext, execute, scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, comparisonWords, orderWordsAt, subLimbs, BitVec.add_assoc,
    -BitVec.toNat_sub, -BitVec.toNat_ofNat, -BitVec.toNat_or]
  simp only [single_borrow, sub_lo, borrow_after_sub, Bool.not_not]

private theorem merged_zero (a b c d : Limb) :
    (((a ||| b) ||| c) ||| d) = 0#64 ↔ (⟨a, b, c, d⟩ : Words).value = 0 := by
  rw [BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff, BitVec.or_eq_zero_iff]
  simp only [← BitVec.toNat_inj, Words.value, Crypto.P256.ModAdd.B, Nat.reducePow]
  change ((a.toNat = 0 ∧ b.toNat = 0) ∧ c.toNat = 0) ∧ d.toNat = 0 ↔
    a.toNat + 2^64 * b.toNat + 2^128 * c.toNat + 2^192 * d.toNat = 0
  omega

set_option linter.unusedSimpArgs false in
private theorem gate_effect (s : CPU) (carry : Bool) (borrow : s.reg 5#5 = flagWord carry) :
    let t := execute gateCode s
    t.pc = s.pc + (if carry = true ∧ (comparisonWords s).value ≠ 0 then 26#64 else 332#64) ∧
    t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ comparisonWords t = comparisonWords s ∧
    t.reg 10 = 4#64 := by
  have zero := Crypto.RISCV64.reg_zero s
  let merged := ((s.reg 14#5 ||| s.reg 15#5) ||| s.reg 16#5) ||| s.reg 17#5
  have eq : merged.toNat = 0 ↔ (comparisonWords s).value = 0 := by
    rw [← show (0#64).toNat = 0 from rfl, BitVec.toNat_inj]
    exact merged_zero _ _ _ _
  by_cases nonzero : 0 < merged.toNat
  · have h : (comparisonWords s).value ≠ 0 := fun value => Nat.ne_of_gt nonzero (eq.mpr value)
    dsimp only [merged] at nonzero
    simp only [comparisonWords] at h
    cases carry <;> simp only [flagWord] at borrow <;>
      simp (config := {decide := true}) [gateCode, execute, scalar, comparisonWords,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.Branch.taken, BitVec.add_assoc, zero, borrow, flagWord, h, nonzero,
        -BitVec.toNat_or, -BitVec.toNat_and, -BitVec.toNat_ofNat]
    all_goals simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance]
    exact h
  · have h : (comparisonWords s).value = 0 := eq.mp (by omega)
    dsimp only [merged] at nonzero
    simp only [comparisonWords] at h
    cases carry <;> simp only [flagWord] at borrow <;>
      simp (config := {decide := true}) [gateCode, execute, scalar, comparisonWords,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
        Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        Crypto.RISCV64.Branch.taken, BitVec.add_assoc, zero, borrow, flagWord, h, nonzero,
        -BitVec.toNat_or, -BitVec.toNat_and, -BitVec.toNat_ofNat]
    all_goals simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance]
    exact h

theorem validation_effect (s : CPU) (constants : (orderWordsAt s).value = order) :
    let t := execute (compareCode ++ gateCode) s
    t.pc = s.pc + (if validScalar (comparisonWords s).value then 94#64 else 400#64) ∧
    t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ comparisonWords t = comparisonWords s ∧
    t.reg 10 = 4#64 := by
  rw [Crypto.X25519.Add.RISCV64.execute_append]
  let c := execute compareCode s
  let b := (subLimbs (comparisonWords s) (orderWordsAt s)).2
  obtain ⟨borrow, pc, mem, sp, words⟩ := compare_effect s
  obtain ⟨next, mem', sp', words', status⟩ := gate_effect c b borrow
  refine ⟨?_, mem'.trans mem, sp'.trans sp, words'.trans words, status⟩
  have valid :
      (b = true ∧ (comparisonWords c).value ≠ 0) ↔ validScalar (comparisonWords s).value := by
    unfold b
    rw [borrow_limbs, constants, words, validScalar]
    omega
  rw [next, pc]
  by_cases accepts : validScalar (comparisonWords s).value
  · rw [if_pos accepts, if_pos (valid.mpr accepts)]
    bv_omega
  · rw [if_neg accepts, if_neg (fun h => accepts (valid.mp h))]
    bv_omega

end Discv5.Imported.Secp256k1ECDH.RISCV64
