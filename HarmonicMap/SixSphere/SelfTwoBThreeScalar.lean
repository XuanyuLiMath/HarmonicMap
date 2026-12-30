module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Signs in the final comparison

III.2B.4, `main.tex` lines 11179–11192. The three successive
changes telescope. The last change includes the negative cost,
and the axis-spread constraint is an exact zero.
-/

public section

namespace HarmonicMap

/-- The spread multiplier in (AX5), including the case of vanishing spread. -/
theorem self_axes_multiplier {s : ℝ} (hs : 0 ≤ s) :
    54 * s ≤ 7.114 * (52 * s / 6.85) := by
  rw [← mul_div_assoc, le_div_iff₀ (by norm_num : (0 : ℝ) < 6.85)]
  linarith

/-- The two inequalities in (2B.3), keeping the negative corrected form in the middle. -/
theorem self_two_b_three_scalar {H S S' S'' D A R X L Adj K cost J : ℝ}
    (hD : H - S = D) (hA : S - S' = A) (hs : 0 ≤ S'')
    (hx : S' - S'' = R + X - cost) (hc : cost ≤ 9.14 * J)
    (hr : R = L + Adj) (hk : K = 0) :
    0 ≥ -S'' ∧ -S'' ≥ -H + D + A + X - 9.14 * J + L + Adj + K := by
  exact ⟨neg_nonpos.mpr hs, by linarith only [hD, hA, hx, hc, hr, hk]⟩

end HarmonicMap
