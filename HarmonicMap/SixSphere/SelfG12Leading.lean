module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Scalar conclusion of the localized comparison

III.1.20, `main.tex` lines 9237–9246. Collect the terms after the
degree estimates. The final loss .0035 is the constant part of the
projection cost. Its varying part is covered by the mean coefficient.
-/

public section

namespace HarmonicMap

/-- The leading terms of (GC) imply the rounded inequality (J7). -/
theorem self_g_twelve_leading {z d A v ℓ : ℝ} (hz : 0 < z) (hz' : z ≤ 0.44) (hd : 0 ≤ d)
    (h : let a : ℝ := 0.57
         let b₂ := 2.25 * (1 - a) ^ 2
         let T := 2.5 * b₂ - a * (4.5 - 7.1 * a)
         let F₀ := 4 / (1 - 13 * z / 54) - (13.5 + 30 * a ^ 2) / 18 - 3.5 * b₂
           - 0.8 * a ^ 2 * (1 + 2 * z / 27)
         let F₁ := 4.2 * a ^ 2 + T * (1 + z / 18)
         0.4 * F₀ + (0.852 + 0.308 * A - 0.02 * z - 0.4 * F₁) * (d / z) - 0.0035 +
           (0.486 * v + 0.0538 * ℓ) / z - 0.104 * v - 0.0023 ≤ 0.66) :
    1.60 / (1 - 0.2407 * z) - 1.8689 - 0.00771 * z - 0.0374 * d - 0.104 * v +
      ((0.308 * A - 0.0066) * d + 0.486 * v + 0.0538 * ℓ) / z ≤ 0 := by
  have hc : 4 / (1 - 0.2407 * z) ≤ 4 / (1 - 13 * z / 54) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz']) (by linarith only [hz])
  have ha : 1.60 / (1 - 0.2407 * z) ≤ 0.4 * (4 / (1 - 13 * z / 54)) :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have hm := div_nonneg hd hz.le
  have he : z * (d / z) = d := mul_div_cancel₀ _ hz.ne'
  have hzdiv (a : ℝ) : a / z = a * z⁻¹ := div_eq_mul_inv _ _
  dsimp only at h
  simp only [hzdiv] at h hm he ⊢
  linarith only [h, ha, hz, hd, hm, he]

end HarmonicMap
