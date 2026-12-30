module

public import HarmonicMap.Defs.SelfOCThree
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scalar cost of the odd quadratic pairing

III.5E.1 of `main.tex`. Divide the output weight between the two
columns using the common bound four. Both inputs can vanish.
-/

public section

namespace HarmonicMap

private theorem oc_three_young {A g X Z I : ℝ} (hA : 0 ≤ A) (hg : 0 ≤ g)
    (hx : 0 ≤ X) (hz : 0 ≤ Z)
    (hi : |I| ≤ Real.sqrt (A * g) * Real.sqrt X * Real.sqrt Z)
    (k : ℝ) {d : ℝ} (hd : 0 < d) :
    |k * I| ≤ g * (d * X) + k ^ 2 / (4 * d) * A * Z := by
  have h := pow_le_pow_left₀ (abs_nonneg _) hi 2
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (mul_nonneg hA hg), Real.sq_sqrt hx,
    Real.sq_sqrt hz] at h
  let b := k ^ 2 / (4 * d) * A * Z
  have hb : k ^ 2 * (A * g * X * Z) = 4 * (g * (d * X)) * b := by
    unfold b
    field_simp
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow]
  refine (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans ?_
  rw [hb]
  change _ ≤ (g * (d * X) + b) ^ 2
  linarith only [sq_nonneg (g * (d * X) - b)]

/-- Two weighted matrix estimates imply the odd pairing price (OC3). -/
theorem self_oc_three_payment {A B g X D Z I J z s : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hg : 0 ≤ g) (hx : 0 ≤ X) (hd : 0 ≤ D)
    (hz : 0 ≤ Z) (hs : 0 < s)
    (hk : A + 4 * z ^ 2 * s / 0.4 * B ≤ 4)
    (hi : |I| ≤ Real.sqrt (A * g) * Real.sqrt X * Real.sqrt Z)
    (hj : |J| ≤ Real.sqrt (B * g) * Real.sqrt D * Real.sqrt Z) :
    |I + 2 * z * J| ≤ g * (X + 0.4 / s * D) + Z := by
  have h₁ := oc_three_young hA hg hx hz hi 1 (show (0 : ℝ) < 1 by norm_num)
  have h₂ := oc_three_young hB hg hd hz hj (2 * z) (show 0 < 0.4 / s by positivity)
  rw [one_mul, one_mul] at h₁
  rw [show (2 * z) ^ 2 / (4 * (0.4 / s)) = z ^ 2 * s / 0.4 by field_simp; ring] at h₂
  refine (abs_add_le _ _).trans ?_
  linear_combination h₁ + h₂ + Z / 4 * hk

end HarmonicMap
