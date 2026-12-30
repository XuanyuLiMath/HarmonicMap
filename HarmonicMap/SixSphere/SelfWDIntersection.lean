module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The intersection bound for the weak diagonal

III.4E.3, (WJ3), `main.tex` lines 15412–15430. Weight the two affine
upper bounds by the differences of their slopes from the target slope.
The variable terms cancel, giving the value at the intersection.
-/

public section

namespace HarmonicMap

/-- The two slope inequalities give a uniform bound for every real argument. -/
theorem self_wd_intersection {A q K P y : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hp : 0 ≤ P) (hp' : P ≤ 1) (hl : 0.414 * (A + q) ≤ K) (hu : K ≤ 1.568 * A) :
    (A + q * P) * min (1 - 0.414 * y) (1.825 - 1.568 * y) + K * y ≤
      0.705 * (A + q * P) + 0.716 * K := by
  have h₀ : 0 ≤ A + q * P := by linarith only [hK, hu, mul_nonneg hq hp]
  have h₁ : 0 ≤ 1.568 * (A + q * P) - K := by linarith only [hu, mul_nonneg hq hp]
  have h₂ : 0 ≤ K - 0.414 * (A + q * P) := by
    linarith only [hl, mul_le_mul_of_nonneg_left hp' hq]
  linarith only [h₀, hK,
    mul_le_mul_of_nonneg_left (min_le_left (1 - 0.414 * y) (1.825 - 1.568 * y)) h₁,
    mul_le_mul_of_nonneg_left (min_le_right (1 - 0.414 * y) (1.825 - 1.568 * y)) h₂]

end HarmonicMap
