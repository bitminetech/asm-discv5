import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace Discv5.Imported.Secp256k1PointDouble

structure Point (F : Type) where
  x : F
  y : F
  z : F

variable {F : Type} [Field F]

def OnCurve (p : Point F) : Prop :=
  p.y ^ 2 * p.z = p.x ^ 3 + 7 * p.z ^ 3

def Valid (p : Point F) : Prop :=
  OnCurve p ∧ (p.x ≠ 0 ∨ p.y ≠ 0 ∨ p.z ≠ 0)

def formula (p : Point F) : Point F :=
  ⟨2 * p.x * p.y * (p.y ^ 2 - 63 * p.z ^ 2),
   p.y ^ 4 + 126 * p.y ^ 2 * p.z ^ 2 - 1323 * p.z ^ 4,
   8 * p.y ^ 3 * p.z⟩

def affineDouble (a b : F) : F × F :=
  let slope := (3 * a ^ 2) / (2 * b)
  let x := slope ^ 2 - 2 * a
  (x, slope * (a - x) - b)

def Doubles (p q : Point F) : Prop :=
  Valid q ∧
    ((p.z = 0 ∨ p.y = 0) → q.z = 0) ∧
    (p.z ≠ 0 → p.y ≠ 0 →
      q.z ≠ 0 ∧ (q.x / q.z, q.y / q.z) = affineDouble (p.x / p.z) (p.y / p.z))

private theorem curve_x {p : Point F} (valid : OnCurve p) :
    p.x ^ 3 = p.z * (p.y ^ 2 - 7 * p.z ^ 2) := by
  unfold OnCurve at valid
  calc
    p.x ^ 3 = p.y ^ 2 * p.z - 7 * p.z ^ 3 := by rw [valid]; ring
    _ = _ := by ring

theorem formula_on_curve {p : Point F} (valid : OnCurve p) : OnCurve (formula p) := by
  have cube : (2 * p.x * p.y * (p.y ^ 2 - 63 * p.z ^ 2)) ^ 3 =
      8 * p.x ^ 3 * p.y ^ 3 * (p.y ^ 2 - 63 * p.z ^ 2) ^ 3 := by ring
  unfold OnCurve formula
  dsimp only
  rw [cube, curve_x valid]
  ring

private theorem tangent_numerators (p : Point F) (curve : OnCurve p) :
    let d := 2 * p.y * p.z
    let n := 3 * p.x ^ 2
    let u := n ^ 2 * p.z - 2 * p.x * d ^ 2
    let v := n * (p.x * d ^ 2 - u) - p.y * d ^ 3
    u = p.x * p.z ^ 2 * (p.y ^ 2 - 63 * p.z ^ 2) ∧
    v = p.z ^ 3 * (formula p).y := by
  dsimp only
  have u : (3 * p.x ^ 2) ^ 2 * p.z - 2 * p.x * (2 * p.y * p.z) ^ 2 =
      p.x * p.z ^ 2 * (p.y ^ 2 - 63 * p.z ^ 2) := by
    calc
      _ = p.x * p.z * (9 * p.x ^ 3 - 8 * p.y ^ 2 * p.z) := by ring
      _ = _ := by rw [curve_x curve]; ring
  refine ⟨u, ?_⟩
  rw [u]
  calc
    _ = 9 * p.x ^ 3 * p.z ^ 2 * (p.y ^ 2 + 21 * p.z ^ 2) - 8 * p.y ^ 4 * p.z ^ 3 := by ring
    _ = _ := by rw [curve_x curve]; unfold formula; ring


theorem formula_doubles (p : Point F) (valid : Valid p)
    (charTwo : (2 : F) ≠ 0) (charThree : (3 : F) ≠ 0) (charSeven : (7 : F) ≠ 0) :
    Doubles p (formula p) := by
  have eight : (8 : F) ≠ 0 := by
    rw [show (8 : F) = 2 ^ 3 by ring]
    exact pow_ne_zero _ charTwo
  have constant : (1323 : F) ≠ 0 := by
    rw [show (1323 : F) = 3 ^ 3 * 7 ^ 2 by ring]
    exact mul_ne_zero (pow_ne_zero _ charThree) (pow_ne_zero _ charSeven)
  have zNonzero (z : p.z ≠ 0) (y : p.y ≠ 0) : (formula p).z ≠ 0 :=
    mul_ne_zero (mul_ne_zero eight (pow_ne_zero _ y)) z
  refine ⟨⟨formula_on_curve valid.1, ?_⟩, ?_, ?_⟩
  · by_cases z : p.z = 0
    · have x : p.x = 0 := by
        by_contra hx
        exact pow_ne_zero 3 hx (by simpa [z] using curve_x valid.1)
      have y : p.y ≠ 0 := by
        rcases valid.2 with hx | hy | hz
        · exact (hx x).elim
        · exact hy
        · exact (hz z).elim
      exact Or.inr (Or.inl (by simpa [formula, z] using pow_ne_zero 4 y))
    · by_cases y : p.y = 0
      · exact Or.inr (Or.inl (by simpa [formula, y] using mul_ne_zero constant (pow_ne_zero 4 z)))
      · exact Or.inr (Or.inr (zNonzero z y))
  · rintro (hz | hy)
    · simp [formula, hz]
    · simp [formula, hy]
  · intro z y
    refine ⟨zNonzero z y, ?_⟩
    let d := 2 * p.y * p.z
    let n := 3 * p.x ^ 2
    let u := n ^ 2 * p.z - 2 * p.x * d ^ 2
    let v := n * (p.x * d ^ 2 - u) - p.y * d ^ 3
    have dNonzero : d ≠ 0 := mul_ne_zero (mul_ne_zero charTwo y) z
    have slope : (3 * (p.x / p.z) ^ 2) / (2 * (p.y / p.z)) = n / d := by
      dsimp [n, d]
      field_simp [z, y]
    have ax : (n / d) ^ 2 - 2 * (p.x / p.z) = u / (p.z * d ^ 2) := by
      dsimp [u]
      field_simp [z, dNonzero]
    have ay : n / d * (p.x / p.z - u / (p.z * d ^ 2)) - p.y / p.z =
        v / (p.z * d ^ 3) := by
      dsimp [v]
      field_simp [z, dNonzero]
    have hu : u = p.x * p.z ^ 2 * (p.y ^ 2 - 63 * p.z ^ 2) :=
      (tangent_numerators p valid.1).1
    have hv : v = p.z ^ 3 * (formula p).y :=
      (tangent_numerators p valid.1).2
    unfold affineDouble
    dsimp only
    rw [slope, ax, ay]
    congr 1
    · rw [hu]
      simp only [formula]
      unfold d
      field_simp [z, y, eight]
      ring
    · rw [hv]
      simp only [formula]
      unfold d
      field_simp [z, y, eight]
      ring

end Discv5.Imported.Secp256k1PointDouble
