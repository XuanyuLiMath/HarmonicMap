module

public import HarmonicMap.Defs.SelfWD
import HarmonicMap.SixSphere.SelfWDBudget
import HarmonicMap.SixSphere.SelfWDLinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Applying the degree-two polynomial tests

III.4E.3, `main.tex` lines 15410–15454. At positive radius the
cleared constant coefficient recovers the original diagonal. The two
slope tests give the budget bound and the four endpoint tests supply
the desired quadratic in P.
-/

public section

namespace HarmonicMap

/-- Multiplication by the squared radius clears the reciprocal in C. -/
theorem self_wd_cleared (odd : Bool) {r : ℝ} (hr : 0 < r) :
    r ^ 2 * selfWDC odd r = selfWDCleared odd r := by
  have h : r ^ 2 * (9.34 / r ^ 2) = 9.34 := mul_div_cancel₀ _ (sq_pos_of_pos hr).ne'
  unfold selfWDC selfWDCleared
  linarith only [h]

/-- The six tests in a row of (WJ3) imply its diagonal lower bound. -/
theorem self_wd_apply (odd : Bool) {r R l y P Z q t e d k h : ℝ} (hr : 0 < r)
    (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hp : 0 ≤ P) (hp' : P ≤ 1) (hq : 0 ≤ q)
    (hh : h ≤ q) (hb : R + P + 1.63 * l ≤ min (1 - 0.414 * y) (1.825 - 1.568 * y))
    (hz : Z ≤ P * (q * R + t * l) + e) (ht : selfWDTest odd r q t e d k) :
    d + k * P + h * P ^ 2 ≤ selfWDD odd r R l y Z := by
  have hK : 0 ≤ selfWDK odd r := by
    unfold selfWDK
    exact mul_nonneg (by split <;> norm_num) hr.le
  obtain ⟨h₀, h₁, hc, hk⟩ := ht
  rw [← self_wd_cleared odd hr] at hc
  exact (self_wd_linear (sq_pos_of_pos hr) hl hl' hp hh hc hk).trans
    (self_wd_budget hK hq hp hp' (sub_nonneg.mp h₀) (sub_nonneg.mp h₁) hb hz)

end HarmonicMap
