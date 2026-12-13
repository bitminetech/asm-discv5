import ImportedProofs.Secp256k1Verify.ARM64.SignatureCompare
import Proofs.P256ModMul.ReduceWide

namespace Discv5.Imported.Secp256k1Verify.ARM64

open Arm64 (Instr Reg State)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.P256.ModAdd (Words subLimbs subWord)
open Crypto.P256.ModAdd.ARM64 (readLimbs subtract_with_borrow)
open Crypto.P256.ModMul (radix wideValue reduceWide reduceWide_value)
open Crypto.P256.PointLoad.ARM64 (modulusLimbs)
open Crypto.Kzg.FrFromBytes (borrow_limbs)

set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

def subtractBound : List Instr :=
  [.addSubShift .W64 .SUBS .x13 .x9 .x13 .LSL 0,
    .addSubCarry .W64 .SUBS .x14 .x10 .x14,
    .addSubCarry .W64 .SUBS .x15 .x11 .x15,
    .addSubCarry .W64 .SUBS .x16 .x12 .x16]

def selectReduced : List Instr :=
  [.condSelect .W64 .CSEL .x9 .x13 .x9 .CS, .condSelect .W64 .CSEL .x10 .x14 .x10 .CS,
    .condSelect .W64 .CSEL .x11 .x15 .x11 .CS, .condSelect .W64 .CSEL .x12 .x16 .x12 .CS]

def reduceOrder : List Instr := loadBound .x26 ++ (subtractBound ++ selectReduced)

theorem hash_reduce_checked : Crypto.Poly1305.ARM64.checkStraightLine image 0x108 reduceOrder = true :=
  by decide +kernel

theorem point_reduce_checked : Crypto.Poly1305.ARM64.checkStraightLine image 0x2a0 reduceOrder = true :=
  by decide +kernel

private theorem result_of_sub (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) carry).1 = (subWord a b (!carry)).1 := by
  simpa only [Bool.not_not] using (subtract_with_borrow a b (!carry)).1

private theorem carry_of_sub (a b : Word) (carry : Bool) :
    (Arm64.AddWithCarry64 a (~~~b) carry).2.c = !(subWord a b (!carry)).2 := by
  simpa only [Bool.not_not] using (subtract_with_borrow a b (!carry)).2

structure Subtracted (s t : State) : Prop where
  words : modulusLimbs t = (subLimbs (loadedLimbs s) (modulusLimbs s)).1
  carry : t.pstate.c = !(subLimbs (loadedLimbs s) (modulusLimbs s)).2
  scalar : loadedLimbs t = loadedLimbs s
  result : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x22 = s.readReg64 .x22
  order : t.readReg64 .x26 = s.readReg64 .x26
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 16#64
  live : t.status = s.status

open Arm64 in
set_option linter.unusedSimpArgs false in
theorem subtract_bound (s : State) : Subtracted s (runDecoded subtractBound s) := by
  constructor <;> simp (config := {decide := true})
    [subtractBound, runDecoded, execInstWithSvc, execAddSubCarry, execAddSubShift, evalAddSub, shiftVal,
      shift64, State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setPState,
      State.advancePC, RegFile.write, RegFile.read, loadedLimbs, modulusLimbs, subLimbs, Reg.x9, Reg.x10,
      Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15, Reg.x16, result_of_sub, carry_of_sub, BitVec.add_assoc]

structure Selected (s t : State) : Prop where
  words : loadedLimbs t = if s.pstate.c = true then modulusLimbs s else loadedLimbs s
  result : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x22 = s.readReg64 .x22
  order : t.readReg64 .x26 = s.readReg64 .x26
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 16#64
  live : t.status = s.status

open Arm64 in
set_option linter.unusedSimpArgs false in
theorem select_reduced (s : State) : Selected s (runDecoded selectReduced s) := by
  cases carry : s.pstate.c <;> constructor <;> simp (config := {decide := true})
    [selectReduced, runDecoded, execInstWithSvc, execCondSelect, State.readReg, State.writeReg,
      State.readReg64, State.writeReg64, State.advancePC, RegFile.write, RegFile.read, loadedLimbs,
      modulusLimbs, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x13, Reg.x14, Reg.x15, Reg.x16,
      ConditionHolds, carry, BitVec.add_assoc]

structure Reduced (s t : State) : Prop where
  value : (loadedLimbs t).value = (loadedLimbs s).value % order
  result : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x22 = s.readReg64 .x22
  orderPtr : t.readReg64 .x26 = s.readReg64 .x26
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 40#64
  live : t.status = s.status

theorem reduce_order (s : State) (access : FourWords s (s.readReg64 .x26))
    (orderValue : (readLimbs s.mem (s.readReg64 .x26)).value = order) :
    Reduced s (runDecoded reduceOrder s) := by
  let u := runDecoded (loadBound .x26) s
  let v := runDecoded subtractBound u
  have first : BoundLoaded s u .x26 := bound_loaded s _ (.inl rfl) access
  have second : Subtracted u v := subtract_bound u
  have third := select_reduced v
  rw [reduceOrder, run_append, run_append]
  refine ⟨?_, third.result.trans (second.result.trans first.result),
    third.output.trans (second.output.trans first.output), third.order.trans (second.order.trans first.order),
    third.stack.trans (second.stack.trans first.stack), third.memory.trans (second.memory.trans first.memory),
    ?_, third.live.trans (second.live.trans first.live)⟩
  · let original := loadedLimbs s
    let limit := readLimbs s.mem (s.readReg64 .x26)
    have small : original.value < 2 * limit.value := by
      have fits : original.value < radix := original.value_lt
      have half : radix ≤ 2 * order := by decide +kernel
      change limit.value = order at orderValue
      omega
    have same : loadedLimbs (runDecoded selectReduced v) = reduceWide original limit 0#64 := by
      rw [third.words, second.carry, second.words, second.scalar, first.scalar, first.words]
      change (if (!(subLimbs original limit).2) = true then _ else _) = _
      cases borrow : (subLimbs original limit).2 <;> simp [reduceWide, borrow] <;> rfl
    have reduced := reduceWide_value original limit 0#64 (by simpa [wideValue] using small)
    rw [same, reduced]
    have exactOrder : limit.value = order := orderValue
    simp only [wideValue, BitVec.toNat_zero, Nat.mul_zero, Nat.add_zero, exactOrder]
    change (if original.value < order then original.value else original.value - order) = original.value % order
    by_cases below : original.value < order
    · rw [if_pos below, Nat.mod_eq_of_lt below]
    · rw [if_neg below, Nat.mod_eq_sub_mod (by omega : order ≤ original.value)]
      rw [Nat.mod_eq_of_lt (by omega : original.value - order < order)]
  · rw [third.pc, second.pc, first.pc]
    simp only [BitVec.add_assoc]
    rfl

end Discv5.Imported.Secp256k1Verify.ARM64
