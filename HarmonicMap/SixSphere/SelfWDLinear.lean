module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Endpoint interpolation in the degree-two estimate

III.4E.3, `main.tex` lines 15420–15454. The two polynomial checks
at each endpoint bound the constant and linear coefficients in P.
Interpolate them separately using the positive factor s for the
constant coefficient.
-/

public section

namespace HarmonicMap

/-- Combine the endpoint tests for the affine coefficients with the quadratic bound. -/
theorem self_wd_linear {s C A K L q t e d k l P h : ℝ} (hs : 0 < s)
    (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hp : 0 ≤ P) (hh : h ≤ q)
    (hc : ∀ u : ℝ, u = 0 ∨ u = 0.10 →
      0 ≤ s * C - s * (0.705 * A + 0.716 * K + e + d + u * (L - 1.63 * A)))
    (hk : ∀ u : ℝ, u = 0 ∨ u = 0.10 →
      0 ≤ A - 0.705 * q - k - u * (t - 1.63 * q)) :
    d + k * P + h * P ^ 2 ≤ C - 0.705 * A - 0.716 * K - e - l * (L - 1.63 * A) +
      (A - 0.705 * q - l * (t - 1.63 * q)) * P + q * P ^ 2 := by
  have hd : d ≤ C - 0.705 * A - 0.716 * K - e - l * (L - 1.63 * A) := by
    apply le_of_mul_le_mul_left _ hs
    linarith only [mul_nonneg (sub_nonneg.mpr hl') (hc 0 (.inl rfl)),
      mul_nonneg hl (hc 0.10 (.inr rfl))]
  have hk' : k ≤ A - 0.705 * q - l * (t - 1.63 * q) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hl') (hk 0 (.inl rfl)),
      mul_nonneg hl (hk 0.10 (.inr rfl))]
  exact add_le_add (add_le_add hd (mul_le_mul_of_nonneg_right hk' hp))
    (mul_le_mul_of_nonneg_right hh (sq_nonneg P))

end HarmonicMap
