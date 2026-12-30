module

public import Mathlib.Analysis.Real.Sqrt
import HarmonicMap.SixSphere.SelfXOPrices
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Cost of the odd quadratic and cubic coupling

III.5D.2 of `main.tex`, (OC1). Reserve 3.31 on the cubic for the
derivative pairing, using s(1 − s) ≤ 1/4. Both cubic coefficients
are strictly positive even when the moment budget vanishes.
-/

public section

namespace HarmonicMap

/-- Pay the two mixed terms from the quadratic mass, derivative and cubic mass. -/
theorem self_oc_price {s g σ : ℝ} (hs : 0 < s) (hs' : s ≤ 1) (hσ : 0 ≤ σ)
    (hg : 5 / 3 * σ ≤ g) (x y z : ℝ) :
    2 * Real.sqrt (31.7 * σ * (1 - s)) * y * z + Real.sqrt (3280 * σ) * x * z ≤
      (13.5 * g + 2.40) * x ^ 2 + (1.44 * g / s) * y ^ 2 + (19 + 41 * σ) * z ^ 2 := by
  have hy : (2 * Real.sqrt (31.7 * σ * (1 - s))) ^ 2 ≤
      4 * 3.31 * (1 * (1.44 * g / s)) := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg (by positivity) (sub_nonneg.mpr hs')),
      one_mul, ← mul_div_assoc, le_div_iff₀ hs]
    linarith only [hg, hσ, mul_nonneg hσ (sq_nonneg (s - 1 / 2))]
  have hx : Real.sqrt (3280 * σ) ^ 2 ≤
      4 * (15.69 + 41 * σ) * (1 * (13.5 * g + 2.40)) := by
    rw [Real.sq_sqrt (by positivity)]
    linarith only [hg, hσ, mul_le_mul_of_nonneg_left hg hσ, sq_nonneg (σ - 0.2)]
  linarith only [self_xo_complete (by norm_num) hy z y, self_xo_complete (by positivity) hx z x]

end HarmonicMap
