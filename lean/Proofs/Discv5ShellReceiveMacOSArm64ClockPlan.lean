import Proofs.Discv5ShellReceiveMacOSArm64Carry
import Proofs.Discv5ShellReceiveMacOSWait

namespace Discv5.ShellReceive.MacOS.ARM64
open Arm64 Discv5.Baseline
open Discv5.ShellReceive.MacOSWait
open Discv5.ShellReceive.MacOSAbsoluteClock

structure ClockInputs where
  numerator : BitVec 32
  denominator : BitVec 32
  numeratorPositive : 0 < numerator.toNat
  denominatorPositive : 0 < denominator.toNat

def ClockInputs.scale (parameters : ClockInputs) : Scale :=
  ⟨parameters.numerator.toNat, parameters.denominator.toNat, parameters.numeratorPositive,
    parameters.denominatorPositive, parameters.numerator.isLt, parameters.denominator.isLt⟩

def ClockInputs.units (parameters : ClockInputs) : Address := parameters.denominator.zeroExtend 64 * 1000000

theorem units_exact (parameters : ClockInputs) :
    parameters.units.toNat = parameters.scale.denominator * 1000000 := by
  rw [ClockInputs.units, BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show parameters.denominator.toNat < 2^64 by
      exact Nat.lt_trans parameters.denominator.isLt (by decide))]
  exact Nat.mod_eq_of_lt (units_fit_word parameters.denominator.isLt)

def ClockInputs.high (inputs : ClockInputs) : Address := (-1#64) / inputs.units

theorem high_exact (parameters : ClockInputs) :
    parameters.high.toNat = horizon parameters.scale.denominator := by
  unfold ClockInputs.high horizon
  rw [BitVec.toNat_udiv, units_exact]
  rfl

def ClockInputs.raw (parameters : ClockInputs) (tick : Address) : Address := tick * parameters.numerator.zeroExtend 64

theorem raw_exact (parameters : ClockInputs) (tick : Address) :
    (parameters.raw tick).toNat = residue tick.toNat parameters.scale.numerator := by
  rw [ClockInputs.raw, BitVec.toNat_mul, BitVec.zeroExtend, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (show parameters.numerator.toNat < 2^64 by
      exact Nat.lt_trans parameters.numerator.isLt (by decide))]
  rfl

theorem clock_scaled (parameters : ClockInputs) (tick : Address) :
    (parameters.raw tick / parameters.units).toNat = parameters.scale.sample tick.toNat := by
  rw [BitVec.toNat_udiv, units_exact, raw_exact, Scale.sample,
    Nat.mod_eq_of_lt (show tick.toNat < modulus from tick.isLt)]

theorem machine_threshold (parameters : ClockInputs) (deadline : Address)
    (fits : deadline.toNat ≤ parameters.high.toNat) :
    (deadline * parameters.units).toNat = threshold deadline.toNat parameters.scale.denominator := by
  rw [high_exact] at fits
  have positive : 0 < parameters.scale.denominator * 1000000 :=
    Nat.mul_pos parameters.denominatorPositive (by decide)
  have bound := (Nat.le_div_iff_mul_le positive).mp fits
  change deadline.toNat * (parameters.scale.denominator * 1000000) ≤ modulus - 1 at bound
  have width : deadline.toNat * (parameters.scale.denominator * 1000000) < 2^64 := by
    change deadline.toNat * (parameters.scale.denominator * 1000000) < modulus
    have pos : 0 < modulus := by decide
    omega
  rw [BitVec.toNat_mul, units_exact, Nat.mod_eq_of_lt width]
  rfl

def nativeRound (gap numerator : Address) : Address :=
  let quotient := gap / numerator
  if gap - quotient * numerator = 0 then quotient else quotient + 1

theorem round_exact (gap numerator : Address) (positive : 0 < numerator.toNat) :
    (nativeRound gap numerator).toNat = stepsTo gap.toNat numerator.toNat := by
  let q := gap / numerator
  have quotient : q.toNat = gap.toNat / numerator.toNat := BitVec.toNat_udiv ..
  have decomposition := Nat.mod_add_div gap.toNat numerator.toNat
  have product : q.toNat * numerator.toNat ≤ gap.toNat := by
    rw [quotient, Nat.mul_comm]
    omega
  have mul : (q * numerator).toNat = q.toNat * numerator.toNat := by
    rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt product gap.isLt)]
  have remain : (gap - q * numerator).toNat = gap.toNat % numerator.toNat := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, mul]; exact product), mul, quotient, Nat.mul_comm]
    omega
  have fits : stepsTo gap.toNat numerator.toNat < 2^64 :=
    Nat.lt_of_le_of_lt (ceiling_steps_fit positive) gap.isLt
  unfold nativeRound stepsTo
  change (if gap - q * numerator = 0 then q else q + 1).toNat =
    gap.toNat / numerator.toNat + (if gap.toNat % numerator.toNat = 0 then 0 else 1)
  by_cases exactDivide : gap.toNat % numerator.toNat = 0
  · have zero : gap - q * numerator = 0 := BitVec.eq_of_toNat_eq (remain.trans exactDivide)
    rw [if_pos zero, if_pos exactDivide, Nat.add_zero, quotient]
  · have nonzero : gap - q * numerator ≠ 0 := fun zero => exactDivide (remain.symm.trans
      (congrArg BitVec.toNat zero))
    rw [if_neg nonzero, if_neg exactDivide, BitVec.toNat_add, quotient]
    change (gap.toNat / numerator.toNat + 1) % 2^64 = _
    have result : gap.toNat / numerator.toNat + 1 < 2^64 := by
      simpa [stepsTo, exactDivide] using fits
    rw [Nat.mod_eq_of_lt result]

def deadlinePlan (parameters : ClockInputs) (deadline now tick : Address) : WaitPlan :=
  if parameters.high.toNat < deadline.toNat then .infinite
  else if deadline.toNat ≤ now.toNat then .immediate
  else
    let raw := parameters.raw tick
    let target := deadline * parameters.units
    if (raw / parameters.units).toNat < now.toNat then .immediate
    else if target.toNat ≤ raw.toNat then .immediate
    else
      let delta := nativeRound (target - raw) (parameters.numerator.zeroExtend 64)
      if modulus ≤ tick.toNat + delta.toNat then .infinite
      else .timer (tick + delta).toNat

theorem deadline_plan (parameters : ClockInputs) (deadline now tick : Address) (epoch : Nat)
    (sampled : tick.toNat = epoch % modulus) :
    deadlinePlan parameters deadline now tick = plan parameters.scale deadline.toNat now.toNat epoch := by
  have raw := raw_exact parameters tick
  unfold deadlinePlan plan
  dsimp only
  rw [high_exact]
  by_cases beyond : horizon parameters.scale.denominator < deadline.toNat
  · simp only [if_pos beyond]
  · rw [if_neg beyond, if_neg beyond]
    by_cases elapsed : deadline.toNat ≤ now.toNat
    · simp only [if_pos elapsed]
    · rw [if_neg elapsed, if_neg elapsed, BitVec.toNat_udiv, units_exact,
        machine_threshold parameters deadline (by rw [high_exact]; omega), raw, sampled]
      by_cases decreased : residue (epoch % modulus) parameters.scale.numerator /
          (parameters.scale.denominator * 1000000) < now.toNat
      · simp only [if_pos decreased]
      · rw [if_neg decreased, if_neg decreased]
        by_cases due : threshold deadline.toNat parameters.scale.denominator ≤
            residue (epoch % modulus) parameters.scale.numerator
        · simp only [if_pos due]
        · rw [if_neg due, if_neg due]
          have width : (parameters.numerator.zeroExtend 64).toNat = parameters.scale.numerator := by
            rw [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt
              (Nat.lt_trans parameters.numerator.isLt (by decide : 2^32 < 2^64))]
            rfl
          have before : parameters.raw tick ≤ deadline * parameters.units := by
            rw [BitVec.le_def, raw, sampled, machine_threshold parameters deadline (by rw [high_exact]; omega)]
            omega
          have gap : ((deadline * parameters.units) - parameters.raw tick).toNat =
              threshold deadline.toNat parameters.scale.denominator -
                residue (epoch % modulus) parameters.scale.numerator := by
            rw [BitVec.toNat_sub_of_le before,
              machine_threshold parameters deadline (by rw [high_exact]; omega), raw, sampled]
          let delta := nativeRound ((deadline * parameters.units) - parameters.raw tick)
            (parameters.numerator.zeroExtend 64)
          have exactDelta : delta.toNat = stepsTo (threshold deadline.toNat parameters.scale.denominator -
              residue (epoch % modulus) parameters.scale.numerator) parameters.scale.numerator := by
            unfold delta
            rw [round_exact _ _ (by rw [width]; exact parameters.numeratorPositive), gap, width]
          change (if modulus ≤ epoch % modulus + delta.toNat then .infinite else
              WaitPlan.timer (tick + delta).toNat) = _
          rw [exactDelta]
          split
          · rfl
          · rename_i withoutCarry
            rw [BitVec.toNat_add, sampled, exactDelta, show (2^64 : Nat) = modulus from rfl,
              Nat.mod_eq_of_lt (Nat.lt_of_not_ge withoutCarry)]

end Discv5.ShellReceive.MacOS.ARM64
