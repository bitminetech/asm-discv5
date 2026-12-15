import Proofs.Discv5ShellReceiveMacOSAbsoluteClock
import Reference.Discv5ShellReceive

namespace Discv5.ShellReceive.MacOSWait

open Discv5.ShellReceive (validError)
open Discv5.ShellReceive.MacOSAbsoluteClock

structure Scale where
  numerator : Nat
  denominator : Nat
  numeratorPositive : 0 < numerator
  denominatorPositive : 0 < denominator
  numeratorFits : numerator < 2^32
  denominatorFits : denominator < 2^32

def Scale.sample (scale : Scale) (absolute : Nat) : Nat :=
  residue (absolute % modulus) scale.numerator / (scale.denominator * 1000000)

inductive WaitPlan where
  | immediate
  | infinite
  | timer (absoluteTick : Nat)
  deriving DecidableEq

def plan (scale : Scale) (deadline firstScalar absolute : Nat) : WaitPlan :=
  let tick := absolute % modulus
  let raw := residue tick scale.numerator
  let units := scale.denominator * 1000000
  let target := threshold deadline scale.denominator
  if deadline > horizon scale.denominator then .infinite
  else if deadline ≤ firstScalar then .immediate
  else if raw / units < firstScalar then .immediate
  else if target ≤ raw then .immediate
  else
    let rounded := tick + stepsTo (target - raw) scale.numerator
    if modulus ≤ rounded then .infinite else .timer rounded

/-- A successful owned queue has exactly one active filter. A timer-only
read receipt carries the kernel's unsigned deadline comparison. Spurious
kernel wakeups stay inside poll, while interruptions use its native errno. -/
inductive PollResult (wait : WaitPlan) where
  | socket (revents : UInt16) (nonzero : revents ≠ 0)
  | timer (due serviceTick : Nat) (usesTimer : wait = .timer due)
      (activated : due ≤ serviceTick % modulus)
  | immediateIdle (immediate : wait = .immediate)
  | failed (errno : UInt32) (nativeError : validError .macos errno)
  | pending (nonImmediate : wait ≠ .immediate)
  | cancelled

theorem timer_origin_certified {scale : Scale} {deadline firstScalar origin due serviceTick : Nat}
    (planUsed : plan scale deadline firstScalar origin = .timer due)
    (ordered : origin ≤ serviceTick)
    (activated : due ≤ serviceTick % modulus) :
    (origin / modulus) * modulus + due ≤ serviceTick ∧
      ((origin % modulus) * scale.numerator / modulus) * modulus +
          threshold deadline scale.denominator ≤ due * scale.numerator := by
  unfold plan at planUsed
  simp only [gt_iff_lt] at planUsed
  split at planUsed
  · contradiction
  split at planUsed
  · contradiction
  split at planUsed
  · contradiction
  split at planUsed
  next elapsed => contradiction
  next future =>
    split at planUsed
    · contradiction
    · cases planUsed
      exact ⟨observed_unsigned_due_is_after_origin ordered activated,
        chosen_tick_crosses_lifted_threshold scale.numeratorPositive (Nat.lt_of_not_ge future)⟩

theorem infinite_clock_unattainable {scale : Scale} {deadline firstScalar origin : Nat}
    (wait : plan scale deadline firstScalar origin = .infinite) :
    ∀ sampled, origin / modulus = sampled / modulus → origin ≤ sampled →
        scale.sample sampled < deadline := by
  intro sampled epoch ordered
  unfold plan at wait
  simp only [gt_iff_lt] at wait
  split at wait
  next beyond =>
    unfold Scale.sample
    apply Nat.lt_of_not_ge
    intro attained
    have unitsPositive := Nat.mul_pos scale.denominatorPositive (show 0 < 1000000 by decide)
    have maxRaw := Nat.mod_lt ((sampled % modulus) * scale.numerator) (by decide : 0 < modulus)
    have scalarBound : residue (sampled % modulus) scale.numerator /
        (scale.denominator * 1000000) ≤ horizon scale.denominator := by
      apply Nat.div_le_div_right
      unfold residue
      omega
    omega
  next within =>
    split at wait
    · contradiction
    split at wait
    · contradiction
    split at wait
    · contradiction
    next future =>
      split at wait
      next carry =>
        have here := Nat.mod_add_div origin modulus
        have there := Nat.mod_add_div sampled modulus
        rw [← epoch] at there
        have sampleOrder : origin % modulus ≤ sampled % modulus := by omega
        have sampledFits := Nat.mod_lt sampled (by decide : 0 < modulus)
        have thresholdFits : threshold deadline scale.denominator < modulus := by
          have fits := (Nat.le_div_iff_mul_le
            (Nat.mul_pos scale.denominatorPositive (show 0 < 1000000 by decide))).1
            (Nat.le_of_not_gt within)
          change deadline * (scale.denominator * 1000000) ≤ modulus - 1 at fits
          show deadline * (scale.denominator * 1000000) < modulus
          have nonzero : 0 < modulus := by decide
          omega
        have impossible := absolute_carry_means_no_remaining_sample scale.numeratorPositive
          (Nat.lt_of_not_ge future) thresholdFits carry sampleOrder sampledFits
        apply Nat.lt_of_not_ge
        intro attained
        have reached := (scalar_gte_iff_threshold scale.denominatorPositive).1 attained
        omega
      · contradiction

theorem sample_direct (scale : Scale) (absolute : Nat) :
    scale.sample absolute = residue absolute scale.numerator / (scale.denominator * 1000000) := by
  unfold Scale.sample residue
  congr 1
  rw [Nat.mul_mod absolute, Nat.mul_mod (absolute % modulus), Nat.mod_mod]

theorem immediate_has_clock_evidence {scale : Scale} {deadline earlier observed : Nat}
    (ordered : earlier ≤ observed)
    (wait : plan scale deadline (scale.sample earlier) observed = .immediate) :
    deadline ≤ scale.sample earlier ∨ deadline ≤ scale.sample observed ∨
      (earlier * scale.numerator / modulus) * modulus +
        threshold deadline scale.denominator < observed * scale.numerator := by
  unfold plan at wait
  simp only [gt_iff_lt] at wait
  split at wait
  · contradiction
  next within =>
    split at wait
    next first => exact Or.inl first
    next future =>
      split at wait
      next decreased =>
        apply Or.inr
        apply Or.inr
        have sampleOrder : scale.sample observed < scale.sample earlier := decreased
        rw [sample_direct, sample_direct] at sampleOrder
        have thresholdFits : threshold deadline scale.denominator < modulus := by
          have fits := (Nat.le_div_iff_mul_le
            (Nat.mul_pos scale.denominatorPositive (show 0 < 1000000 by decide))).1
            (Nat.le_of_not_gt within)
          change deadline * (scale.denominator * 1000000) ≤ modulus - 1 at fits
          show deadline * (scale.denominator * 1000000) < modulus
          have nonzero : 0 < modulus := by decide
          omega
        exact carried_threshold_was_reached ordered sampleOrder thresholdFits
      next increasing =>
        split at wait
        next reached => exact Or.inr (Or.inl ((scalar_gte_iff_threshold scale.denominatorPositive).2 reached))
        next finite =>
          split at wait <;> contradiction

def intelScale : Scale :=
  ⟨1, 1, by decide, by decide, by decide, by decide⟩

set_option maxRecDepth 4096 in
theorem intel_plan (deadline sampled : Nat) :
    plan intelScale deadline (intelScale.sample sampled) sampled =
      if deadline > horizon 1 then .infinite
      else if deadline ≤ intelScale.sample sampled then .immediate
      else .timer (threshold deadline 1) := by
  by_cases beyond : deadline > horizon 1
  · unfold plan
    simp only [intelScale, beyond, if_true]
  · by_cases elapsed : deadline ≤ intelScale.sample sampled
    · have near : ¬ horizon intelScale.denominator < deadline := beyond
      unfold plan
      simp only [near, beyond, if_false, elapsed, if_true]
    · have near : ¬ horizon intelScale.denominator < deadline := beyond
      have tickBound : sampled % modulus < modulus := Nat.mod_lt _ (by decide)
      have residueInterval : residue (sampled % modulus) 1 = sampled % modulus := by
        simp only [residue, Nat.mul_one, Nat.mod_mod]
      have future : sampled % modulus < threshold deadline 1 := by
        have lower := scalar_gte_iff_threshold (denominator := 1) (deadline := deadline)
          (residueSample := sampled % modulus) (by decide)
        have value : intelScale.sample sampled = (sampled % modulus) / (1 * 1000000) := by
          exact congrArg (fun n => n / (1 * 1000000)) residueInterval
        rw [value] at elapsed
        exact Nat.lt_of_not_ge (fun reached => elapsed (lower.2 reached))
      have targetFits : threshold deadline 1 < modulus := by
        have within := (Nat.le_div_iff_mul_le (by decide : 0 < 1 * 1000000)).1
          (Nat.le_of_not_gt beyond)
        change deadline * (1 * 1000000) ≤ modulus - 1 at within
        unfold threshold
        omega
      have rounded : sampled % modulus + stepsTo (threshold deadline 1 - sampled % modulus) 1 =
          threshold deadline 1 := by
        simp only [stepsTo, Nat.div_one, Nat.mod_one, if_true, Nat.add_zero]
        omega
      have stable : ¬ residue (sampled % modulus) intelScale.numerator /
          (intelScale.denominator * 1000000) < intelScale.sample sampled := Nat.lt_irrefl _
      have belowTarget : ¬ threshold deadline intelScale.denominator ≤
          residue (sampled % modulus) intelScale.numerator := by
        change ¬ threshold deadline 1 ≤ residue (sampled % modulus) 1
        rw [residueInterval]
        exact Nat.not_le_of_lt future
      have due : sampled % modulus + stepsTo
          (threshold deadline intelScale.denominator - residue (sampled % modulus) intelScale.numerator)
          intelScale.numerator = threshold deadline 1 := by
        change sampled % modulus + stepsTo (threshold deadline 1 - residue (sampled % modulus) 1) 1 = _
        rwa [residueInterval]
      unfold plan
      rw [if_neg near, if_neg elapsed, if_neg stable, if_neg belowTarget,
        due, if_neg (Nat.not_le_of_lt targetFits), if_neg beyond, if_neg elapsed]

end Discv5.ShellReceive.MacOSWait
