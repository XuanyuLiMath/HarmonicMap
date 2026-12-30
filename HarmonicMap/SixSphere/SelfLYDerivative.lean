module

public import HarmonicMap.Defs.SelfLW
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The derivative bounds in (6B.5)

III.6B.3 of `main.tex`. First bound the common cubic
multiplier. The only two variable tests are the two
symmetric rows of (6B.4).
-/

public section

namespace HarmonicMap

/-- Bounds for ν on the radius interval. -/
theorem self_ly_nu {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) : 0 ≤ selfLWNu r ∧ selfLWNu r ≤ 0.402 := by
  have h₂ : r ^ 2 ≤ 1 := pow_le_one₀ hr hr'
  have h₄ : r ^ 4 ≤ 1 := pow_le_one₀ hr hr'
  have h₃ : r ^ 3 ≤ 1 := pow_le_one₀ hr hr'
  have h₀ : 0 ≤ 0.45230625 - 0.0485775 * r ^ 2 - 0.00210375 * r ^ 4 := by
    linarith only [h₂, h₄]
  have h₁ : 0 ≤ 0.45230625 - 0.0485775 * (1 + r + r ^ 2) -
      0.00210375 * (1 + r + r ^ 2 + r ^ 3 + r ^ 4) := by
    linarith only [h₂, h₄, h₃, hr']
  unfold selfLWNu
  constructor
  · linarith only [mul_nonneg hr h₀]
  · linarith only [mul_nonneg (sub_nonneg.mpr hr') h₁]

/-- Second line of (6B.5) after division by the common derivative factor. -/
theorem self_ly_derivative {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let c := selfLWNu r
    5 / 36 * (2 + 0 * c) ^ 2 ≤ 0.20 * (25 / 9) ∧
    1 / 144 * (14 + -2 * c) ^ 2 ≤ 0.49 * (25 / 9) ∧
    3 / 16 * (-2 + -0.4 * c) ^ 2 + 1 / 24 * (4 + 4 / 3 * c) ^ 2 ≤ 0.63 * (25 / 9) ∧
    1 / 60 * (10 + 0 * c) ^ 2 + 0.30 * (0 + 0 * c) ^ 2 ≤ 0.60 * (25 / 9) := by
  intro c
  obtain ⟨hc, hc'⟩ := self_ly_nu hr hr'
  have hs := mul_nonneg hc (sub_nonneg.mpr hc')
  refine ⟨by norm_num, ?_, ?_, by norm_num⟩
  · unfold c
    linarith only [hc, hs]
  · unfold c
    linarith only [hc', hs]

end HarmonicMap
