module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Row II at the endpoint of the mean interval

III.1.8, `main.tex` lines 6511–6519. At `e_* = 0.065` the factor
`R₀` is 1.39. Completing a square in the spread and energy variables
removes the reciprocal in the spread term. A second square in the
square root of the spread gives the strict inequality.
-/

open scoped Real

public section

namespace HarmonicMap

/-- The strict endpoint comparison for the second conclusion of (G2). -/
theorem self_second_endpoint {z d : ℝ} (hz : 0 < z) (hz' : z ≤ 0.94)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) :
    let B := 1.68 / (1 - 0.2407 * z) - 2.0422 - 0.00782 * z +
      ((0.047 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.03978) * d
    let M := 8.81 - 1.13 * d + 1.036 * z + 2.03 * z ^ 2
    1.39 * ((0.194 + 0.144 * z * 1.39) / 4 + 0.172 * d) + 1.35 * √(d * 1.39 * 0.065) <
      B + M * 0.065 := by
  have hg : 1.68 * (1 + 0.2407 * z) ≤ 1.68 / (1 - 0.2407 * z) := by
    rw [le_div_iff₀ (by linarith only [hz'])]
    linarith only [sq_nonneg z]
  have ha : 0.8 * d ≤ 21 * d / (9 + 23 * d) := by
    rw [le_div_iff₀ (by linarith only [hd])]
    linarith only [mul_le_mul_of_nonneg_right hd' hd]
  have hp : 0.672 * d - 0.394 * z ≤ (0.047 + 0.308 * (21 * d / (9 + 23 * d))) / z * d := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hz]
    linarith only [mul_le_mul_of_nonneg_right hz' hd, mul_le_mul_of_nonneg_right ha hd,
      sq_nonneg (0.394 * z - 0.311 * d), sq_nonneg d]
  have hs : 1.35 * √(d * 1.39 * 0.065) ≤ 0.406 * √d := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt hd]
    linarith only [hd]
  have hq : 0.406 * √d < 0.143 + 0.319 * d := by
    linarith only [sq_nonneg (0.319 * √d - 0.203), Real.sq_sqrt hd]
  dsimp only
  linarith only [hg, hp, hs, hq, hz, hd, sq_nonneg z]

end HarmonicMap
