module

public import Mathlib.Basic.Real.Basic
import HarmonicMap.SixSphere.SelfWDIntersection
import Mathlib.Tactic.Linarith

/-!
# The quadratic lower bound for the weak diagonal

III.4E.3, (WJ3), `main.tex` lines 15410–15439. Applying the intersection
bound to the total budget leaves a quadratic in P whose coefficients
depend affinely on the squared weak slope.
-/

public section

namespace HarmonicMap

/-- The common budget estimate for both parities and all rows satisfying the slope bounds. -/
theorem self_wd_budget {C A K L q t e l P R y Z : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q)
    (hp : 0 ≤ P) (hp' : P ≤ 1) (hl : 0.414 * (A + q) ≤ K) (hu : K ≤ 1.568 * A)
    (hr : R + P + 1.63 * l ≤ min (1 - 0.414 * y) (1.825 - 1.568 * y))
    (hz : Z ≤ P * (q * R + t * l) + e) :
    C - 0.705 * A - 0.716 * K - e - l * (L - 1.63 * A) +
      (A - 0.705 * q - l * (t - 1.63 * q)) * P + q * P ^ 2 ≤
      C - A * R - L * l - K * y - Z := by
  have h₀ : 0 ≤ A + q * P := by linarith only [hK, hu, mul_nonneg hq hp]
  linarith only [hz, mul_le_mul_of_nonneg_left hr h₀,
    self_wd_intersection (y := y) hK hq hp hp' hl hu]

end HarmonicMap
