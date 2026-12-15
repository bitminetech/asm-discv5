import Init

namespace Discv5.ShellReceive.MacOSAbsoluteClock

def modulus : Nat := 18446744073709551616

def stepsTo (gap numerator : Nat) : Nat :=
  gap / numerator + if gap % numerator = 0 then 0 else 1

theorem ceiling_sound {gap numerator : Nat} (positive : 0 < numerator) :
    gap ≤ stepsTo gap numerator * numerator ∧
      stepsTo gap numerator * numerator < gap + numerator := by
  have split := Nat.mod_add_div gap numerator
  have remainder := Nat.mod_lt gap positive
  rw [Nat.mul_comm numerator (gap / numerator)] at split
  unfold stepsTo
  rw [Nat.add_mul]
  by_cases exactDivision : gap % numerator = 0
  · simp only [exactDivision, if_true, Nat.zero_mul, Nat.add_zero]
    omega
  · simp only [exactDivision, if_false, Nat.one_mul]
    omega

theorem ceiling_steps_fit {gap numerator : Nat}
    (positive : 0 < numerator) : stepsTo gap numerator ≤ gap := by
  have round := (ceiling_sound (gap := gap) positive).2
  by_cases tooMany : gap < stepsTo gap numerator
  · have p := Nat.mul_le_mul_right numerator (show gap + 1 ≤ stepsTo gap numerator from tooMany)
    have q : gap ≤ gap * numerator := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left gap (show 1 ≤ numerator by omega)
    rw [Nat.add_mul, Nat.one_mul] at p
    omega
  · omega

theorem units_fit_word {denominator : Nat} (width : denominator < 2 ^ 32) :
    denominator * 1000000 < modulus := by
  unfold modulus
  omega

def residue (tick numerator : Nat) : Nat := tick * numerator % modulus

def threshold (deadline denominator : Nat) : Nat := deadline * (denominator * 1000000)

def horizon (denominator : Nat) : Nat := (modulus - 1) / (denominator * 1000000)

theorem covers_horizon {deadline denominator numerator : Nat}
    (supported : (numerator = 1 ∧ denominator = 1) ∨ (numerator = 125 ∧ denominator = 3))
    (representable : deadline ≤ horizon denominator) :
    threshold deadline denominator + numerator ≤ modulus := by
  rcases supported with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · change deadline ≤ 18446744073709 at representable
    change deadline * 1000000 + 1 ≤ 18446744073709551616
    omega
  · change deadline ≤ 6148914691236 at representable
    change deadline * 3000000 + 125 ≤ 18446744073709551616
    omega

/-- A whole-millisecond threshold is a multiple of one million. The
64-bit modulus has remainder 551616 modulo one million, so this gives a
uniform bound for varying denominators and numerators up to that remainder. -/
theorem uniform_horizon_coverage {deadline denominator numerator : Nat}
    (positive : 0 < denominator)
    (numeratorFit : numerator ≤ 551616)
    (representable : deadline ≤ horizon denominator) :
    threshold deadline denominator + numerator ≤ modulus := by
  have unitsPositive : 0 < denominator * 1000000 := Nat.mul_pos positive (by decide)
  have thresholdFit := (Nat.le_div_iff_mul_le unitsPositive).1 representable
  have within : deadline * denominator * 1000000 ≤ modulus - 1 := by
    rwa [Nat.mul_assoc]
  have quotBound := (Nat.le_div_iff_mul_le (by decide : 0 < 1000000)).2 within
  rw [show (modulus - 1) / 1000000 = 18446744073709 by decide] at quotBound
  unfold threshold
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (Nat.add_le_add (Nat.mul_le_mul_right 1000000 quotBound) numeratorFit)
    (by decide)

theorem tick_sum_fits {tick numerator delta : Nat}
    (tickFits : tick < modulus) (positive : 0 < numerator)
    (noProductWrap : residue tick numerator + delta * numerator < modulus) :
    tick + delta < modulus := by
  let epoch := tick * numerator / modulus
  have before := Nat.mod_add_div (tick * numerator) modulus
  have smaller := Nat.mul_lt_mul_of_pos_right tickFits positive
  have bound : epoch < numerator := by
    have d := (Nat.div_lt_iff_lt_mul (by decide : 0 < modulus)).2
      (show tick * numerator < numerator * modulus by rwa [Nat.mul_comm numerator])
    exact d
  have less : (tick + delta) * numerator < (epoch + 1) * modulus := by
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm epoch]
    change residue tick numerator + modulus * epoch = tick * numerator at before
    omega
  have below := Nat.mul_le_mul_right modulus (show epoch + 1 ≤ numerator by omega)
  have final : (tick + delta) * numerator < modulus * numerator := by
    rw [Nat.mul_comm modulus]
    exact Nat.lt_of_lt_of_le less below
  exact Nat.lt_of_mul_lt_mul_right final

theorem chosen_tick {tick numerator denominator deadline : Nat}
    (tickFits : tick < modulus) (positive : 0 < numerator)
    (future : residue tick numerator < threshold deadline denominator)
    (covered : threshold deadline denominator + numerator ≤ modulus) :
    let delta := stepsTo (threshold deadline denominator - residue tick numerator) numerator
    tick + delta < modulus ∧
      threshold deadline denominator ≤ residue (tick + delta) numerator := by
  dsimp only
  let delta := stepsTo (threshold deadline denominator - residue tick numerator) numerator
  change tick + delta < modulus ∧ threshold deadline denominator ≤ residue (tick + delta) numerator
  have ceiling := ceiling_sound (gap := threshold deadline denominator - residue tick numerator) positive
  have noProductWrap : residue tick numerator + delta * numerator < modulus := by
    change threshold deadline denominator - residue tick numerator ≤ delta * numerator ∧
      delta * numerator < threshold deadline denominator - residue tick numerator + numerator at ceiling
    omega
  refine ⟨tick_sum_fits tickFits positive noProductWrap, ?_⟩
  unfold residue at *
  have deltaFits : delta * numerator < modulus := by omega
  rw [Nat.add_mul, Nat.add_mod, Nat.mod_eq_of_lt deltaFits, Nat.mod_eq_of_lt noProductWrap]
  change threshold deadline denominator - tick * numerator % modulus ≤ delta * numerator ∧ _ at ceiling
  omega

theorem before_chosen_tick {tick numerator denominator deadline advance : Nat}
    (positive : 0 < numerator)
    (future : residue tick numerator < threshold deadline denominator)
    (covered : threshold deadline denominator + numerator ≤ modulus)
    (prior : advance < stepsTo (threshold deadline denominator - residue tick numerator) numerator) :
    residue (tick + advance) numerator < threshold deadline denominator := by
  let gap := threshold deadline denominator - residue tick numerator
  let delta := stepsTo gap numerator
  have rounding := (ceiling_sound (gap := gap) positive).2
  have advanceBound := Nat.mul_le_mul_right numerator (show advance + 1 ≤ delta by exact prior)
  rw [Nat.add_mul, Nat.one_mul] at advanceBound
  have strictlyBefore : residue tick numerator + advance * numerator < threshold deadline denominator := by
    dsimp [gap, delta] at rounding advanceBound
    omega
  have noWrap : residue tick numerator + advance * numerator < modulus := by omega
  unfold residue at *
  have incrementFits : advance * numerator < modulus := by omega
  rw [Nat.add_mul, Nat.add_mod, Nat.mod_eq_of_lt incrementFits, Nat.mod_eq_of_lt noWrap]
  exact strictlyBefore

theorem scalar_gte_iff_threshold {residueSample denominator deadline : Nat}
    (denominatorPositive : 0 < denominator) :
    deadline ≤ residueSample / (denominator * 1000000) ↔
      threshold deadline denominator ≤ residueSample := by
  unfold threshold
  exact Nat.le_div_iff_mul_le (Nat.mul_pos denominatorPositive (by decide))

theorem lower_scalar_certifies_epoch_carry
    {referenceTick observedTick numerator denominator : Nat}
    (ordered : referenceTick ≤ observedTick)
    (decreased : residue observedTick numerator / (denominator * 1000000) <
        residue referenceTick numerator / (denominator * 1000000)) :
    referenceTick * numerator / modulus < observedTick * numerator / modulus := by
  have orderProduct := Nat.mul_le_mul_right numerator ordered
  have orderEpoch := Nat.div_le_div_right (c := modulus) orderProduct
  by_cases strictly : referenceTick * numerator / modulus < observedTick * numerator / modulus
  · exact strictly
  have sameEpoch : referenceTick * numerator / modulus =
      observedTick * numerator / modulus := by omega
  have referenceSplit := Nat.mod_add_div (referenceTick * numerator) modulus
  rw [sameEpoch] at referenceSplit
  have observedSplit := Nat.mod_add_div (observedTick * numerator) modulus
  have orderResidue : residue referenceTick numerator ≤ residue observedTick numerator := by
    unfold residue
    omega
  exact False.elim ((Nat.not_lt_of_ge (Nat.div_le_div_right (c := denominator * 1000000) orderResidue)) decreased)

theorem observed_unsigned_due_is_after_origin {origin sampled due : Nat}
    (elapsed : origin ≤ sampled) (receipt : due ≤ sampled % modulus) :
    (origin / modulus) * modulus + due ≤ sampled := by
  have quo := Nat.div_le_div_right (c := modulus) elapsed
  have eq := Nat.mod_add_div sampled modulus
  have scaled := Nat.mul_le_mul_right modulus quo
  rw [Nat.mul_comm (sampled / modulus)] at scaled
  omega

/-- Even when the rounded target itself carries, no strictly earlier native
tick has attained the threshold in the originating raw product epoch. -/
theorem earlier_ticks_stay_below_threshold {tick numerator denominator deadline advance : Nat}
    (positive : 0 < numerator)
    (future : residue tick numerator < threshold deadline denominator)
    (thresholdFits : threshold deadline denominator < modulus)
    (prior : advance < stepsTo (threshold deadline denominator - residue tick numerator) numerator) :
    residue (tick + advance) numerator < threshold deadline denominator := by
  let gap := threshold deadline denominator - residue tick numerator
  let delta := stepsTo gap numerator
  have rounding := (ceiling_sound (gap := gap) positive).2
  have advanceBound := Nat.mul_le_mul_right numerator (show advance + 1 ≤ delta by exact prior)
  rw [Nat.add_mul, Nat.one_mul] at advanceBound
  have before : residue tick numerator + advance * numerator < threshold deadline denominator := by
    dsimp [gap, delta] at rounding advanceBound
    omega
  have noWrap : residue tick numerator + advance * numerator < modulus := by omega
  unfold residue at *
  have incrementFits : advance * numerator < modulus := by omega
  rw [Nat.add_mul, Nat.add_mod, Nat.mod_eq_of_lt incrementFits, Nat.mod_eq_of_lt noWrap]
  exact before

theorem absolute_carry_means_no_remaining_sample {tick sampled numerator denominator deadline : Nat}
    (positive : 0 < numerator)
    (future : residue tick numerator < threshold deadline denominator)
    (thresholdFits : threshold deadline denominator < modulus)
    (carry : modulus ≤ tick + stepsTo (threshold deadline denominator - residue tick numerator) numerator)
    (observed : tick ≤ sampled)
    (sameMachEpoch : sampled < modulus) :
    residue sampled numerator < threshold deadline denominator := by
  have prior : sampled - tick <
      stepsTo (threshold deadline denominator - residue tick numerator) numerator := by omega
  have result := earlier_ticks_stay_below_threshold positive future thresholdFits prior
  rwa [Nat.add_sub_of_le observed] at result

theorem chosen_tick_crosses_lifted_threshold {tick numerator denominator deadline : Nat}
    (positive : 0 < numerator)
    (future : residue tick numerator < threshold deadline denominator) :
    (tick * numerator / modulus) * modulus + threshold deadline denominator ≤
      (tick + stepsTo (threshold deadline denominator - residue tick numerator) numerator) * numerator := by
  have rounded := (ceiling_sound (gap := threshold deadline denominator - residue tick numerator)
    positive).1
  have split := Nat.mod_add_div (tick * numerator) modulus
  rw [Nat.mul_comm modulus] at split
  rw [Nat.add_mul]
  change residue tick numerator + (tick * numerator / modulus) * modulus = tick * numerator at split
  omega

theorem rounded_absolute_at_most_modulus {tick numerator denominator deadline : Nat}
    (tickFits : tick < modulus) (positive : 0 < numerator)
    (future : residue tick numerator < threshold deadline denominator)
    (thresholdFits : threshold deadline denominator < modulus) :
    tick + stepsTo (threshold deadline denominator - residue tick numerator) numerator ≤ modulus := by
  let delta := stepsTo (threshold deadline denominator - residue tick numerator) numerator
  by_cases greater : modulus < tick + delta
  · have prior : modulus - tick < delta := by omega
    have cannot := earlier_ticks_stay_below_threshold positive future thresholdFits prior
    rw [Nat.add_sub_of_le (Nat.le_of_lt tickFits)] at cannot
    have round := (ceiling_sound (gap := threshold deadline denominator - residue tick numerator)
      positive).2
    have productOrder := Nat.mul_le_mul_right numerator (show modulus - tick + 1 ≤ delta from prior)
    rw [Nat.add_mul, Nat.one_mul] at productOrder
    have noWrap : residue tick numerator + (modulus - tick) * numerator < modulus := by
      dsimp [delta] at productOrder
      omega
    have result := tick_sum_fits tickFits positive noWrap
    omega
  · omega

/-- A lower later scalar is checked evidence of carry in the raw product.
The deadline's threshold lies strictly before that product epoch boundary. -/
theorem carried_threshold_was_reached
    {referenceTick observedTick numerator denominator deadline : Nat}
    (ordered : referenceTick ≤ observedTick)
    (decreased : residue observedTick numerator / (denominator * 1000000) <
        residue referenceTick numerator / (denominator * 1000000))
    (thresholdFits : threshold deadline denominator < modulus) :
    (referenceTick * numerator / modulus) * modulus + threshold deadline denominator <
      observedTick * numerator := by
  have epoch := lower_scalar_certifies_epoch_carry ordered decreased
  have laterBoundary := Nat.mul_le_mul_right modulus
    (show referenceTick * numerator / modulus + 1 ≤ observedTick * numerator / modulus by omega)
  have observedSplit := Nat.mod_add_div (observedTick * numerator) modulus
  rw [Nat.add_mul, Nat.one_mul] at laterBoundary
  rw [Nat.mul_comm modulus] at observedSplit
  omega

/-- The hidden unbounded Mach tick lets the timer's unsigned due comparison
certify expiry in the originating Mach epoch, even if delivery was delayed. -/
theorem timer_receipt_proves_original_threshold
    {origin sampled numerator denominator deadline : Nat}
    (positive : 0 < numerator)
    (ordered : origin ≤ sampled)
    (future : residue (origin % modulus) numerator < threshold deadline denominator)
    (covered : threshold deadline denominator + numerator ≤ modulus)
    (due : origin % modulus +
        stepsTo (threshold deadline denominator - residue (origin % modulus) numerator) numerator
      ≤ sampled % modulus) :
    let target := origin % modulus +
      stepsTo (threshold deadline denominator - residue (origin % modulus) numerator) numerator
    (origin / modulus) * modulus + target ≤ sampled ∧
      threshold deadline denominator ≤ residue target numerator := by
  dsimp only
  have originFits := Nat.mod_lt origin (by decide : 0 < modulus)
  have reaches := chosen_tick originFits positive future covered
  exact ⟨observed_unsigned_due_is_after_origin ordered due, reaches.2⟩

end Discv5.ShellReceive.MacOSAbsoluteClock
