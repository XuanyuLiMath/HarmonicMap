module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Leading coefficients for (G19)

III.1.27, `main.tex` lines 10333–10372. Keep the spread term
centered at one sixth before rounding the constant on the right.
-/

public section

namespace HarmonicMap

/-- The leading terms of the localized comparison with remaining charge X. -/
theorem self_g_nineteen_leading {z d A X : ℝ} (hz : 0 < z) (hz' : z ≤ 0.388) (hd : 0 ≤ d)
    (h : let a : ℝ := 0.57
         let b₂ := 2.25 * (1 - a) ^ 2
         let T := 2.5 * b₂ - a * (4.5 - 7.1 * a)
         let F₀ := 4 / (1 - 13 * z / 54) - (13.5 + 30 * a ^ 2) / 18 - 3.5 * b₂
           - 0.8 * a ^ 2 * (1 + 2 * z / 27)
         let F₁ := 4.2 * a ^ 2 + T * (1 + z / 18)
         0.4 * F₀ + (0.852 + 0.308 * A - 0.02 * z - 0.4 * F₁) * (d / z) -
           0.0023 + X ≤ 0.66) :
    (0.308 * A - 0.0066) * d - 0.0374 * z * (d - 1 / 6) + z * X ≤
      z * (1.87155 + 0.00771 * z - 1.60 / (1 - 0.2407 * z)) := by
  have hc : 4 / (1 - 0.2407 * z) ≤ 4 / (1 - 13 * z / 54) :=
    div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz']) (by linarith only [hz])
  have ha : 1.60 / (1 - 0.2407 * z) ≤ 0.4 * (4 / (1 - 13 * z / 54)) :=
    (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hc (by norm_num))
  have he : z * (d / z) = d := mul_div_cancel₀ _ hz.ne'
  have h₁ : (0.308 * A - 0.0066) * (d / z) - 0.0374 * (d - 1 / 6) + X ≤
      1.87155 + 0.00771 * z - 1.60 / (1 - 0.2407 * z) := by
    dsimp only at h
    linarith only [h, ha, hz, hd, div_nonneg hd hz.le, he]
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left h₁ hz.le)
  rw [mul_add z, mul_sub z, mul_left_comm z _ (d / z), he]
  ring

end HarmonicMap
