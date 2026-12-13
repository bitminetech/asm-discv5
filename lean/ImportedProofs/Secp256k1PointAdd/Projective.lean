import ImportedProofs.Secp256k1PointAdd.Plan
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination

namespace Discv5.Imported.Secp256k1PointAdd

open Secp256k1PointDouble (Point OnCurve Valid FieldElement prime affineDouble)

variable {F : Type} [Field F]

/-- Homogeneous RCB addition formula over the field, with curve parameter b = 7. -/
def formula (p q : Point F) : Point F :=
  let xx := p.x * q.x
  let yy := p.y * q.y
  let zz := p.z * q.z
  let xy := p.x * q.y + p.y * q.x
  let yz := p.y * q.z + p.z * q.y
  let xz := p.x * q.z + p.z * q.x
  ⟨xy * (yy - 21 * zz) - yz * (21 * xz),
   (yy - 21 * zz) * (yy + 21 * zz) + 21 * xz * (3 * xx),
   (yy + 21 * zz) * yz + 3 * xx * xy⟩

set_option maxRecDepth 8000 in
theorem calculate_formula (p q : Point F) : calculate p q = formula p q := by
  simp only [calculate, stages, List.foldl_cons, List.foldl_nil, Stage.apply,
    Operand.read, Secp256k1PointDouble.Operation.eval, initial, reduceCtorEq, if_true, if_false]
  unfold formula
  congr 1 <;> ring

/-- Affine coordinates, with `none` representing the unique point at infinity. -/
def affine [DecidableEq F] (p : Point F) : Option (F × F) :=
  if p.z = 0 then none else some (p.x / p.z, p.y / p.z)

def secant (a b c d : F) : F × F :=
  let slope := (d - b) / (c - a)
  let x := slope ^ 2 - a - c
  (x, slope * (a - x) - b)

/-- Secant-and-tangent group addition on affine curve points and infinity. -/
def groupAdd [DecidableEq F] : Option (F × F) → Option (F × F) → Option (F × F)
  | none, right => right
  | left, none => left
  | some (a, b), some (c, d) =>
    if a = c then
      if b = d ∧ b ≠ 0 then some (affineDouble a b) else none
    else some (secant a b c d)

def Adds [DecidableEq F] (p q out : Point F) : Prop :=
  Valid out ∧ affine out = groupAdd (affine p) (affine q)

def scale (k : F) (p : Point F) : Point F :=
  ⟨k * p.x, k * p.y, k * p.z⟩

theorem scale_curve {p : Point F} (hp : OnCurve p) (k : F) : OnCurve (scale k p) := by
  unfold OnCurve scale at *
  dsimp only at *
  linear_combination k ^ 3 * hp

theorem scale_affine [DecidableEq F] (p : Point F) {k : F} (hk : k ≠ 0) :
    affine (scale k p) = affine p := by
  by_cases hz : p.z = 0
  · simp [affine, scale, hz]
  · simp only [affine, scale, mul_ne_zero hk hz, hz, if_false, Option.some.injEq, Prod.mk.injEq]
    constructor <;> field_simp

theorem scale_valid_iff (p : Point F) {k : F} (hk : k ≠ 0) :
    Valid (scale k p) ↔ Valid p := by
  have inverse : scale k⁻¹ (scale k p) = p := by
    cases p
    simp [scale, ← mul_assoc, inv_mul_cancel₀ hk]
  have validScale {r : Point F} (hr : Valid r) {u : F} (hu : u ≠ 0) : Valid (scale u r) := by
    refine ⟨scale_curve hr.1 u, ?_⟩
    rcases hr.2 with hx | hy | hz
    · exact Or.inl (mul_ne_zero hu hx)
    · exact Or.inr (Or.inl (mul_ne_zero hu hy))
    · exact Or.inr (Or.inr (mul_ne_zero hu hz))
  exact ⟨fun h => inverse ▸ validScale h (inv_ne_zero hk), fun h => validScale h hk⟩

theorem formula_scale (k l : F) (p q : Point F) :
    formula (scale k p) (scale l q) = scale ((k * l) ^ 2) (formula p q) := by
  simp only [formula, scale, Point.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

theorem formula_comm (p q : Point F) : formula p q = formula q p := by
  simp only [formula, Point.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private theorem formula_infinity (y : F) (q : Point F) :
    formula ⟨0, y, 0⟩ q = scale (y ^ 2 * q.y) q := by
  simp only [formula, scale, Point.mk.injEq]
  exact ⟨by ring, by ring, by ring⟩

private theorem normalize (p : Point F) (hz : p.z ≠ 0) :
    p = scale p.z ⟨p.x / p.z, p.y / p.z, 1⟩ := by
  cases p
  simp only [scale, mul_one, Point.mk.injEq, and_true]
  constructor <;> field_simp

private def binaryPower (a : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, e =>
    let h := binaryPower a fuel (e / 2)
    (h * h * (if e % 2 = 0 then 1 else a)) % prime

private theorem binaryPower_cast (a fuel e : Nat) (fits : e < 2 ^ fuel) :
    (binaryPower a fuel e : FieldElement) = (a : FieldElement) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have zero : e = 0 := by simpa using fits
    simp [binaryPower, zero]
  | succ fuel ih =>
    rw [pow_succ] at fits
    have small : e / 2 < 2 ^ fuel := by omega
    simp only [binaryPower, ZMod.natCast_mod, Nat.cast_mul, ih _ small]
    have split : e = e / 2 + e / 2 + e % 2 := by omega
    have h : (a : FieldElement) ^ e = (a : FieldElement) ^ (e / 2) *
        (a : FieldElement) ^ (e / 2) * (a : FieldElement) ^ (e % 2) := by
      conv_lhs => rw [split]
      rw [pow_add, pow_add]
    rw [h]
    by_cases he : e % 2 = 0
    · simp [he]
    · have one : e % 2 = 1 := by omega
      simp [one]

set_option maxRecDepth 8000 in
private theorem no_root (a k : Nat) (hk : 0 < k) (hdiv : k ∣ prime - 1)
    (aNZ : (a : FieldElement) ≠ 0)
    (cert : binaryPower a 256 ((prime - 1) / k) ≠ 1)
    (reduced : binaryPower a 256 ((prime - 1) / k) < prime) :
    ∀ x : FieldElement, x ^ k ≠ a := by
  intro x h
  have xNZ : x ≠ 0 := by
    rintro rfl
    exact aNZ (by simpa [zero_pow (Nat.ne_of_gt hk)] using h.symm)
  have fits : (prime - 1) / k < 2 ^ 256 :=
    Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide +kernel)
  have hp := ZMod.pow_card_sub_one_eq_one xNZ
  have e : k * ((prime - 1) / k) = prime - 1 := Nat.mul_div_cancel' hdiv
  rw [← e, pow_mul, h, ← binaryPower_cast _ _ _ fits] at hp
  have val := congrArg ZMod.val hp
  apply cert
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt reduced,
    ZMod.val_one'' (show prime ≠ 1 by decide +kernel)] using val

set_option maxRecDepth 8000 in
theorem cube_ne_neg_seven (x : FieldElement) : x ^ 3 ≠ -7 := by
  have h := no_root (prime - 7) 3 (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) x
  convert h using 2

set_option maxRecDepth 8000 in
private theorem square_ne_three (x : FieldElement) : x ^ 2 ≠ 3 :=
  no_root 3 2 (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) x

private theorem affine_y_ne_zero {x y : FieldElement} (h : y ^ 2 = x ^ 3 + 7) :
    y ≠ 0 := by
  rintro rfl
  apply cube_ne_neg_seven x
  linear_combination -h

private theorem y_ne_zero {p : Point FieldElement} (hp : Valid p) : p.y ≠ 0 := by
  by_cases hz : p.z = 0
  · have hx : p.x = 0 := by
      by_contra hn
      apply pow_ne_zero 3 hn
      simpa [OnCurve, hz] using hp.1.symm
    simpa [hx, hz] using hp.2
  · let q : Point FieldElement := ⟨p.x / p.z, p.y / p.z, 1⟩
    have hcurve : OnCurve q :=
      ((scale_valid_iff q hz).mp ((normalize p hz) ▸ hp)).1
    have h := affine_y_ne_zero (show (p.y / p.z) ^ 2 = (p.x / p.z) ^ 3 + 7 by
      simpa [OnCurve, q] using hcurve)
    rintro hpy
    exact h (by simp [hpy])

private def secantX (a b c d : F) : F := (d - b) ^ 2 - (a + c) * (c - a) ^ 2

private def secantY (a b c d : F) : F :=
  (d - b) * (a * (c - a) ^ 2 - secantX a b c d) - b * (c - a) ^ 3

private theorem secant_coords (a b c d : F) (h : c - a ≠ 0) :
    secant a b c d = (secantX a b c d / (c - a) ^ 2,
      secantY a b c d / (c - a) ^ 3) := by
  apply Prod.ext <;> simp only [secant, secantY, secantX] <;> field_simp <;> ring

private theorem secant_curve (a b c d : F) (hp : b ^ 2 = a ^ 3 + 7)
    (hq : d ^ 2 = c ^ 3 + 7) (h : c - a ≠ 0) :
    (secant a b c d).2 ^ 2 = (secant a b c d).1 ^ 3 + 7 := by
  let s := (d - b) / (c - a)
  have slope : s * (c - a) = d - b := div_mul_cancel₀ _ h
  have root : (c - a) * ((c - a) * s ^ 2 + 2 * b * s - (a ^ 2 + a * c + c ^ 2)) = 0 := by
    linear_combination (s * (c - a) + d + b) * slope + hq - hp
  have factor := (mul_eq_zero.mp root).resolve_left h
  change (s * (a - (s ^ 2 - a - c)) - b) ^ 2 = (s ^ 2 - a - c) ^ 3 + 7
  linear_combination hp + (s ^ 2 - 2 * a - c) * factor

private theorem secant_x (a b c d : F) (hp : b ^ 2 = a ^ 3 + 7)
    (hq : d ^ 2 = c ^ 3 + 7) :
    let out := formula ⟨a, b, 1⟩ ⟨c, d, 1⟩
    out.x * (c - a) ^ 2 = secantX a b c d * out.z := by
  dsimp [formula, secantX, secantY]
  linear_combination
    (-3 * a ^ 2 * c * d - 3 * a * b * c ^ 2 + 3 * a * c ^ 2 * d - b ^ 2 * d + b * d ^ 2 - 21 * b + 2 * c ^ 3 * d + d ^ 3 + 14 * d) * hp +
    (3 * a ^ 3 * b + a ^ 3 * d + 3 * a ^ 2 * b * c - 3 * a ^ 2 * c * d - 3 * a * b * c ^ 2 - b * d ^ 2 + 21 * b - 14 * d) * hq

private theorem secant_y (a b c d : F) (hp : b ^ 2 = a ^ 3 + 7)
    (hq : d ^ 2 = c ^ 3 + 7) :
    let out := formula ⟨a, b, 1⟩ ⟨c, d, 1⟩
    out.y * (c - a) ^ 3 = secantY a b c d * out.z := by
  dsimp [formula, secantX, secantY]
  linear_combination
    (-3 * a ^ 2 * b * c * d - 9 * a ^ 2 * c ^ 4 + 15 * a ^ 2 * c * d ^ 2 - 3 * a * b ^ 2 * c ^ 2 + 6 * a * b * c ^ 2 * d + 6 * a * c ^ 5 - 15 * a * c ^ 2 * d ^ 2 - 84 * a * c ^ 2 - b ^ 3 * d + 2 * b ^ 2 * d ^ 2 - 21 * b ^ 2 + 2 * b * c ^ 3 * d + 35 * b * d + 2 * c ^ 3 * d ^ 2 + 42 * c ^ 3 - 2 * d ^ 4 + 14 * d ^ 2 - 147) * hp +
    (9 * a ^ 5 * c - 6 * a ^ 4 * c ^ 2 - 2 * a ^ 3 * b * d - 2 * a ^ 3 * d ^ 2 - 42 * a ^ 3 - 6 * a ^ 2 * b * c * d + 3 * a ^ 2 * c * d ^ 2 + 189 * a ^ 2 * c + 3 * a * b * c ^ 2 * d - 105 * a * c ^ 2 + b * d ^ 3 - 35 * b * d + 7 * d ^ 2 + 147) * hq

private theorem secant_neg_y (a b c d : F) (hp : b ^ 2 = a ^ 3 + 7)
    (hq : d ^ 2 = c ^ 3 + 7) :
    let out := formula ⟨a, b, 1⟩ ⟨c, d, 1⟩
    out.z = secantY a b c (-d) := by
  dsimp [formula, secantX, secantY]
  linear_combination
    (-b - 2 * d) * hp +
    (-2 * b - d) * hq

private theorem affine_formula_secant (a b c d : FieldElement)
    (hp : b ^ 2 = a ^ 3 + 7) (hq : d ^ 2 = c ^ 3 + 7) (h : a ≠ c) :
    let out := formula ⟨a, b, 1⟩ ⟨c, d, 1⟩
    Valid out ∧ affine out = some (secant a b c d) := by
  let out := formula ⟨a, b, 1⟩ ⟨c, d, 1⟩
  have delta := sub_ne_zero.mpr h.symm
  have negCurve : (-d) ^ 2 = c ^ 3 + 7 := by rw [neg_sq, hq]
  have hn := affine_y_ne_zero (secant_curve a b c (-d) hp negCurve delta)
  rw [secant_coords a b c (-d) delta] at hn
  have hz : out.z ≠ 0 := by
    rw [secant_neg_y a b c d hp hq]
    intro zero
    exact hn (by simp [zero])
  have hx : out.x / out.z = (secant a b c d).1 := by
    rw [secant_coords a b c d delta]
    dsimp only
    exact (div_eq_div_iff hz (pow_ne_zero _ delta)).mpr (secant_x a b c d hp hq)
  have hy : out.y / out.z = (secant a b c d).2 := by
    rw [secant_coords a b c d delta]
    dsimp only
    exact (div_eq_div_iff hz (pow_ne_zero _ delta)).mpr (secant_y a b c d hp hq)
  have normalizedCurve : OnCurve (⟨out.x / out.z, out.y / out.z, 1⟩ : Point FieldElement) := by
    simp only [OnCurve, mul_one, one_pow, hx, hy]
    exact secant_curve a b c d hp hq delta
  change Valid out ∧ affine out = some (secant a b c d)
  refine ⟨⟨?_, Or.inr (Or.inr hz)⟩, ?_⟩
  · exact (normalize out hz).symm ▸ scale_curve normalizedCurve out.z
  · simp only [affine, hz, if_false, Option.some.injEq]
    exact Prod.ext hx hy

private theorem affine_formula_opposite (a b : FieldElement) (hp : b ^ 2 = a ^ 3 + 7) :
    let out := formula ⟨a, b, 1⟩ ⟨a, -b, 1⟩
    Valid out ∧ affine out = none := by
  let out := formula ⟨a, b, 1⟩ ⟨a, -b, 1⟩
  have hx : out.x = 0 := by dsimp [out, formula]; ring
  have hz : out.z = 0 := by dsimp [out, formula]; ring
  have hy : out.y ≠ 0 := by
    intro hy
    apply square_ne_three ((a ^ 3 + 70) / 42)
    have cert : (a ^ 3 + 70) ^ 2 = (42 : FieldElement) ^ 2 * 3 := by
      dsimp [out, formula] at hy
      linear_combination hy - (a ^ 3 + b ^ 2 + 7) * hp
    have h42 : (42 : FieldElement) ≠ 0 := by decide +kernel
    field_simp
    exact cert
  change Valid out ∧ affine out = none
  exact ⟨⟨by simp [OnCurve, hx, hz], Or.inr (Or.inl hy)⟩, by simp [affine, hz]⟩

private theorem affine_formula_double (a b : FieldElement) (hp : b ^ 2 = a ^ 3 + 7) :
    let out := formula ⟨a, b, 1⟩ ⟨a, b, 1⟩
    Valid out ∧ affine out = some (affineDouble a b) := by
  let p : Point FieldElement := ⟨a, b, 1⟩
  have eq : formula p p = Secp256k1PointDouble.formula p := by
    unfold formula Secp256k1PointDouble.formula
    dsimp [p]
    congr 1
    · ring
    · linear_combination -126 * hp
    · linear_combination -6 * b * hp
  have hpValid : Valid p := ⟨by simpa [OnCurve, p] using hp, Or.inr (Or.inr one_ne_zero)⟩
  have hd := Secp256k1PointDouble.formula_doubles p hpValid
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨hz, value⟩ := hd.2.2 one_ne_zero (affine_y_ne_zero hp)
  rw [show (⟨a, b, 1⟩ : Point FieldElement) = p from rfl, eq]
  exact ⟨hd.1, by simpa [affine, hz, p] using value⟩

private theorem affine_formula (a b c d : FieldElement) (hp : b ^ 2 = a ^ 3 + 7)
    (hq : d ^ 2 = c ^ 3 + 7) :
    let p : Point FieldElement := ⟨a, b, 1⟩
    let q : Point FieldElement := ⟨c, d, 1⟩
    Adds p q (formula p q) := by
  dsimp only
  unfold Adds
  have affine_unit (x y : FieldElement) : affine ⟨x, y, 1⟩ = some (x, y) := by
    simp [affine]
  simp only [affine_unit, groupAdd]
  by_cases hx : a = c
  · subst c
    simp only [if_true]
    by_cases hy : b = d
    · subst d
      rw [if_pos (by simp [affine_y_ne_zero hp])]
      exact affine_formula_double a b hp
    · have hyneg : d = -b := by
        have h : (d - b) * (d + b) = 0 := by linear_combination hq - hp
        exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr (Ne.symm hy)))
      subst d
      simpa only [hy, false_and, if_false] using affine_formula_opposite a b hp
  · simpa only [hx, if_false] using affine_formula_secant a b c d hp hq hx

private theorem infinity_coords {p : Point FieldElement} (hp : Valid p) (hz : p.z = 0) :
    p = ⟨0, p.y, 0⟩ := by
  have hx : p.x = 0 := by
    by_contra hn
    apply pow_ne_zero 3 hn
    simpa [OnCurve, hz] using hp.1.symm
  cases p
  simp_all

theorem formula_adds (p q : Point FieldElement) (hp : Valid p) (hq : Valid q) :
    Adds p q (formula p q) := by
  by_cases hzp : p.z = 0
  · have eq : formula p q = scale (p.y ^ 2 * q.y) q := by
      conv_lhs => rw [infinity_coords hp hzp]
      exact formula_infinity _ _
    have factor := mul_ne_zero (pow_ne_zero 2 (y_ne_zero hp)) (y_ne_zero hq)
    exact ⟨eq ▸ (scale_valid_iff q factor).mpr hq,
      by rw [eq, scale_affine _ factor]; simp [affine, hzp, groupAdd]⟩
  · by_cases hzq : q.z = 0
    · have eq : formula p q = scale (q.y ^ 2 * p.y) p := by
        rw [formula_comm]
        conv_lhs => rw [infinity_coords hq hzq]
        exact formula_infinity _ _
      have factor := mul_ne_zero (pow_ne_zero 2 (y_ne_zero hq)) (y_ne_zero hp)
      exact ⟨eq ▸ (scale_valid_iff p factor).mpr hp,
        by rw [eq, scale_affine _ factor]; simp [affine, hzp, hzq, groupAdd]⟩
    · let a := p.x / p.z
      let b := p.y / p.z
      let c := q.x / q.z
      let d := q.y / q.z
      let p₁ : Point FieldElement := ⟨a, b, 1⟩
      let q₁ : Point FieldElement := ⟨c, d, 1⟩
      have pn : p = scale p.z p₁ := normalize p hzp
      have qn : q = scale q.z q₁ := normalize q hzq
      have cp : b ^ 2 = a ^ 3 + 7 := by
        have h := ((scale_valid_iff p₁ hzp).mp (pn ▸ hp)).1
        simpa [OnCurve, p₁] using h
      have cq : d ^ 2 = c ^ 3 + 7 := by
        have h := ((scale_valid_iff q₁ hzq).mp (qn ▸ hq)).1
        simpa [OnCurve, q₁] using h
      have sum := affine_formula a b c d cp cq
      have eq : formula p q = scale ((p.z * q.z) ^ 2) (formula p₁ q₁) := by
        conv_lhs =>
          arg 1
          rw [pn]
        conv_lhs =>
          arg 2
          rw [qn]
        exact formula_scale _ _ _ _
      have factor := pow_ne_zero 2 (mul_ne_zero hzp hzq)
      exact ⟨eq ▸ (scale_valid_iff _ factor).mpr sum.1,
        by rw [eq, scale_affine _ factor]; simpa [affine, p₁, q₁, a, b, c, d, hzp, hzq] using sum.2⟩

theorem calculate_adds (p q : Point FieldElement) (hp : Valid p) (hq : Valid q) :
    Adds p q (calculate p q) := by
  rw [calculate_formula]
  exact formula_adds p q hp hq

end Discv5.Imported.Secp256k1PointAdd
