module

public import HarmonicMap.Defs.SelfMN
import Mathlib.Tactic.Linarith

/-!
# The upper interval in (FR5)

III.7C.4 of `main.tex`. After removing one square,
each lower bound is affine in both variables separately.
-/

public section

namespace HarmonicMap

/-- Both endpoint tests when y is .725 plus the excess d. -/
theorem self_mn_high {d w : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.275)
    (hw : 0 ≤ w) (hw' : w ≤ 1) :
    0 ≤ selfMNJ (0.725 + d) 0 (1 - w) ∧ 0 ≤ selfMNJ (0.725 + d) (5 / 3) (1 - w) := by
  have h₀ := mul_nonneg hd (sub_nonneg.mpr hw')
  have h₁ := mul_nonneg (sub_nonneg.mpr hd') hw
  have h₂ : 0 ≤ 11 * d + 4.5 * w - 26 * d * w := by linarith only [h₀, h₁, hw]
  have h₃ : 0 ≤ 0.19 + 13.49 * d + 1.63 * w - 20.01 * d * w := by
    linarith only [h₀, h₁, hw']
  dsimp only [selfMNJ, selfMNF, selfMNR]
  rw [max_eq_left (show 0 ≤ 0.725 + d - 0.725 by linarith only [hd])]
  have hp := mul_nonneg hd hw
  constructor
  · linarith only [h₂, sq_nonneg (w - d), hd, hw, hp, sq_nonneg d, sq_nonneg w]
  · linarith only [h₃, sq_nonneg (w - 1.75 * d), hd, hw, hp, sq_nonneg d, sq_nonneg w]

end HarmonicMap
