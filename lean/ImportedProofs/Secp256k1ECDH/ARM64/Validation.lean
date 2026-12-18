import ImportedProofs.Secp256k1ECDH.ARM64.Code
import ImportedProofs.Secp256k1PublicKey.Validation
import Proofs.P256PointLoad.ARMCoordinates

namespace Discv5.Imported.Secp256k1ECDH.ARM64

open Secp256k1PublicKey
open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (checkStraightLine run_append)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.PointLoad.ARM64 (compareModulus compare_effect compare_accept limbs modulusLimbs)

def orderLimbs : Words :=
  ⟨0xbfd25e8cd0364141, 0xbaaedce6af48a03b, 0xfffffffffffffffe, 0xffffffffffffffff⟩

def merge (dst lhs rhs : Reg) : Instr :=
  .logicalShift .W64 .ORR dst lhs rhs .LSL 0

def maskCode : List Instr :=
  [merge .x13 .x9 .x10, merge .x14 .x11 .x12, merge .x13 .x13 .x14,
   .condSelect .W64 .CSEL .x13 .x13 .xzr .CC]

def reject : Instr := .cbz .W64 false .x13 0x68

theorem validation_code :
    checkStraightLine program 0x64 (compareModulus ++ maskCode) = true ∧
    Crypto.Poly1305.ARM64.decodeAt program validityBranch = some reject := by decide +kernel

private theorem packed (a b c d : Limb) :
    (keyWord a b c d).toNat = (⟨a, b, c, d⟩ : Words).value := by
  simp only [keyWord, Words.value, append_value, Crypto.P256.ModAdd.B, Nat.reducePow]
  omega

private theorem order_value : orderLimbs.value = order := by decide +kernel

theorem take_gate (s : State) :
    runDecoded [reject] s =
      s.setPC (s.pc + if s.readReg64 .x13 = 0#64 then 0x68#64 else 4#64) := by
  by_cases zero : s.readReg64 .x13 = 0#64 <;>
    simp [reject, runDecoded, Arm64.execInstWithSvc, Arm64.State.readReg,
      Arm64.State.advancePC, Arm64.State.setPC, zero]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem mask_effect (s : State) :
    let t := runDecoded maskCode s
    t.readReg64 .x13 =
      (if s.pstate.c then 0 else limbOr (limbs s).low (limbs s).midLow
        (limbs s).midHigh (limbs s).high) ∧
    t.pc = s.pc + 16#64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  cases carry : s.pstate.c <;>
    simp (config := {decide := true}) [maskCode, merge, runDecoded, limbs, limbOr,
      Arm64.execInstWithSvc, Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.evalLogical,
      Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x11,
      Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, carry, BitVec.add_assoc]

theorem validation_effect (s : State) (constants : modulusLimbs s = orderLimbs) :
    let t := runDecoded ((compareModulus ++ maskCode) ++ [reject]) s
    t.pc = s.pc + (if validScalar (limbs s).value then 36#64 else 136#64) ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status := by
  rw [run_append, run_append, take_gate]
  let c := runDecoded compareModulus s
  have compare := compare_effect s
  have masked := mask_effect c
  have limb : limbs c = limbs s := by
    simp only [limbs, Arm64.State.readReg64, c, compare.registers]
  have range : c.pstate.c = false ↔ (limbs s).value < order := by
    simpa only [c, constants, order_value] using compare_accept s
  have zero : limbOr (limbs s).low (limbs s).midLow (limbs s).midHigh (limbs s).high = 0#64 ↔
      (limbs s).value = 0 := by
    rw [limbOr_zero_iff, ← BitVec.toNat_inj, packed]
    rfl
  have branch :
      (if c.pstate.c then 0 else limbOr (limbs s).low (limbs s).midLow
        (limbs s).midHigh (limbs s).high) = 0#64 ↔ ¬ validScalar (limbs s).value := by
    cases carry : c.pstate.c
    · have lt := range.mp carry
      simp only [Bool.false_eq_true, if_false, zero, validScalar, lt, and_true]
      omega
    · have nlt : ¬ (limbs s).value < order := by
        intro lt
        have conflict := carry.symm.trans (range.mpr lt)
        contradiction
      simp [validScalar, nlt]
  refine ⟨?_, masked.2.2.1.trans compare.memory, masked.2.2.2.1.trans compare.stack,
    masked.2.2.2.2.trans compare.status⟩
  change (runDecoded maskCode c).pc +
    (if (runDecoded maskCode c).readReg64 .x13 = 0#64 then 0x68#64 else 4#64) = _
  rw [masked.1, masked.2.1, compare.pc, limb]
  by_cases valid : validScalar (limbs s).value
  · rw [if_pos valid, if_neg (fun h => branch.mp h valid)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  · rw [if_neg valid, if_pos (branch.mpr valid)]
    simp only [BitVec.add_assoc, BitVec.reduceAdd]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 5000000 in
theorem validation_registers (s : State) :
    let t := runDecoded ((compareModulus ++ maskCode) ++ [reject]) s
    t.readReg64 .x0 = s.readReg64 .x0 ∧
    t.readReg64 .x19 = s.readReg64 .x19 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    limbs t = limbs s ∧ t.readReg64 .lr = s.readReg64 .lr := by
  rw [run_append, run_append, take_gate]
  let c := runDecoded compareModulus s
  have comparison := compare_effect s
  have sameRegs : c.regs = s.regs := comparison.registers
  simp (config := {decide := true}) [maskCode, merge, limbs, runDecoded,
    Arm64.execInstWithSvc, Arm64.execCondSelect, Arm64.ConditionHolds, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPC,
    Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x11, Arm64.Reg.x12, Arm64.Reg.x13, Arm64.Reg.x14, comparison.registers]

end Discv5.Imported.Secp256k1ECDH.ARM64
