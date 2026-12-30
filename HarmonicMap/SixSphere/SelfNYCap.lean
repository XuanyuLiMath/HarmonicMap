module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Bounds for the two caps on the scalar source

III.7D.1 of `main.tex`. Use the first cap to bound the crossing
point when the slope of the second cap exceeds 4.7.
-/

public section

namespace HarmonicMap

/-- A common affine bound on the smaller cap. -/
theorem self_ny_cap {g h : ℝ} (hg : 0 ≤ g) (hh : 0 ≤ h) :
    min (1 + 0.6 * g) (10.62 * g * h) ≤ 4.7 * (g + 0.05 + 0.08 * h) := by
  by_cases h₁ : 1 + 0.6 * g ≤ 4.7 * (g + 0.05 + 0.08 * h)
  · exact (min_le_left _ _).trans h₁
  refine (min_le_right _ _).trans ?_
  rcases le_total (10.62 * h) 4.7 with hs | hs
  · linarith only [mul_le_mul_of_nonneg_left hs hg, hh]
  · have hc : 4.1 * g ≤ 0.765 - 0.376 * h := by linarith only [h₁]
    linarith only [mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hs),
      sq_nonneg (h - 1.05), hh]

/-- The square-root contribution is controlled by the remaining quadratic terms. -/
theorem self_ny_root {p g : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) :
    0.494 * p ^ 2 * Real.sqrt g ≤ 0.30 * g + 0.204 * p ^ 2 := by
  have h : 0.494 * Real.sqrt g ≤ 0.30 * g + 0.204 := by
    linarith only [sq_nonneg (0.6 * Real.sqrt g - 0.494), Real.sq_sqrt hg]
  have hp₂ : p ^ 2 ≤ 1 := by linarith only [mul_le_mul_of_nonneg_left hp' hp, hp']
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg p), mul_le_mul_of_nonneg_right hp₂ hg]

end HarmonicMap
