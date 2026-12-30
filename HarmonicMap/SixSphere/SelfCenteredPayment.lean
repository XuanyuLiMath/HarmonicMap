module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cost of the negative weights in the centered comparison

III.1.14, `main.tex` lines 7965–7982. The variance bound controls
the pairing of the mean with degree two. The pairing of degrees
two and four costs at most `0.035 q + 0.65 U` after normalization.
-/

open scoped Real

public section

namespace HarmonicMap

/-- The total negative-weight cost in (J4), with the degree-two to
degree-four pairing absorbed into the diagonal coefficients. -/
theorem self_centered_payment {t E q U θ M C : ℝ} (ht : 0 < t) (he : 0 ≤ E)
    (hq : 0 ≤ q) (hu : 0 ≤ U)
    (hm : M ^ 2 ≤ (2 / 63 * (0.0492 * 0.102 - 0.102 ^ 2 / 7)) * (t * E) * (t * q))
    (hc : C ^ 2 ≤ (0.0492 ^ 2 / 16) * (t * q) * (t * U)) :
    12.18 * (0.102 / 7 * (t * E) + 2 * M) + (0.113 + 0.116 * θ) * (t * q)
        + 12.18 * (2 * C + 0.0492 * (t * U)) ≤
      t * (0.178 * E + (0.148 + 0.116 * θ) * q + 1.25 * U + 0.261 * √(E * q)) := by
  have hE := mul_nonneg ht.le he
  have hq' := mul_nonneg ht.le hq
  have hU := mul_nonneg ht.le hu
  have hmean : 24.36 * M ≤ 0.261 * t * √(E * q) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow (0.261 * t), Real.sq_sqrt (mul_nonneg he hq)]
    linarith only [hm, mul_nonneg hE hq']
  have hcross : 24.36 * C ≤ 0.035 * (t * q) + 0.65 * (t * U) := by
    apply le_of_sq_le_sq _ (by positivity)
    linarith only [hc, mul_nonneg hq' hU, sq_nonneg (0.035 * (t * q) - 0.65 * (t * U))]
  linarith only [hmean, hcross, hE, hU]

end HarmonicMap
