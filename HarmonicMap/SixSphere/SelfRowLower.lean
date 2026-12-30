module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# III.1.8. The lower bound in (24)

The tangent of `d A_*` at `d = 3/4` has slope `141/175`.
After including the linear term its slope is `0.48696`, so the
rounded slope `0.4868` applies to the right of the point of contact.
-/

public section

namespace HarmonicMap

private theorem row_one_tangent {d : ℝ} (hd : 0.75 ≤ d) :
    0.3177 + 0.4868 * (d - 0.75) ≤ (0.2388 + 0.308 * (21 * d / (9 + 23 * d))) * d := by
  have h : 0.45 + 141 / 175 * (d - 0.75) ≤ 21 * d / (9 + 23 * d) * d := by
    rw [div_mul_eq_mul_div (21 * d), le_div_iff₀ (by linarith only [hd] : 0 < 9 + 23 * d)]
    linarith only [sq_nonneg (d - 0.75)]
  linarith only [h, hd]

/-- The left side of (24) is bounded by the first line of (GC) less its
constant right side, with the parameters of row I. -/
theorem self_row_lower {z d J : ℝ} (hz : 0 < z) (hz' : z ≤ 2.323)
    (hd : 0.75 ≤ d) (hJ : J ≤ 1.056) :
    let β : ℝ := 0.30
    let γ : ℝ := 0.02
    let a : ℝ := 0.56
    let h₀ := a * (4.5 - 7.1 * a)
    let b₂ := 2.25 * (1 - a) ^ 2
    let T := 2.5 * b₂ - h₀
    let L := 13.5 + 30 * a ^ 2
    let F₀ := 4 / (1 - 13 * z / 54) - L / 18 - 3.5 * b₂ - 0.8 * a ^ 2 * (1 + 2 * z / 27)
    let F₁ := 4.2 * a ^ 2 + T * (1 + z / 18)
    let B := 1.2 / (1 - 0.2407 * z) - 1.6252 - 0.0056 * z + 0.3177 / z
    B + (0.4868 / z - 0.0336) * (d - 0.75) ≤
      β * F₀ + (0.852 + 0.308 * (21 * d / (9 + 23 * d)) - 0.02 * z - β * F₁
        + γ * (23 / 11 - J - z / 66)) * (d / z) - (0.66 + 14 / 11 * γ) := by
  have hc : 1.2 / (1 - 0.2407 * z) ≤ 0.30 * (4 / (1 - 13 * z / 54)) := by
    rw [← mul_div_assoc, show (0.30 : ℝ) * 4 = 1.2 by norm_num]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [hz'])
      (by linarith only [hz])
  have ht : 0.3177 / z + 0.4868 / z * (d - 0.75) ≤
      (0.2388 + 0.308 * (21 * d / (9 + 23 * d))) * (d / z) := by
    rw [div_mul_eq_mul_div, ← add_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (row_one_tangent hd) hz.le
  have hd0 : 0 ≤ d := by linarith only [hd]
  have hm := div_nonneg hd0 hz.le
  have he : z * (d / z) = d := mul_div_cancel₀ _ hz.ne'
  dsimp only
  linarith only [hc, ht, hz, hd0, hm, he, mul_le_mul_of_nonneg_right hJ hm]

end HarmonicMap
