module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The envelopes for the moment ratios

III.7A.1 of `main.tex`. Keep the two bounds on the total
and use the weak last coordinate only on its known interval.
-/

public section

namespace HarmonicMap

/-- The two final inequalities of (FR4), together with the bound used for (FI18). -/
theorem self_mh_ratios {l y r R : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hy : 0 ≤ y)
    (hr : 0 ≤ r)
    (h₃ : (1.049 + 1.30 * l) * (r + R) + 1.63 * l + 0.269 * y < 1)
    (h₄ : r + R ≤ min (1 - 0.429 * y) (1.825 - 1.568 * y) - 1.63 * l) :
    r + R ≤ 0.954 - 0.228 * y - 0.241 * (10 * l) ∧
      14.4 * y + 9.6 * (R + 10 * l) ≤ 25.2 ∧ R + 10 * l ≤ 1.734 := by
  have h : r + R ≤ 0.954 - 0.228 * y - 0.241 * (10 * l) := by
    apply le_of_mul_le_mul_left _ (by linarith : 0 < 1.049 + 1.30 * l)
    linarith only [h₃, hl, hy, mul_le_mul_of_nonneg_right hl' hl,
      mul_le_mul_of_nonneg_right hl' hy]
  obtain ⟨h₁, h₂⟩ := le_min_iff.mp (le_sub_iff_add_le.mp h₄)
  refine ⟨h, ?_, ?_⟩
  · linarith only [h₁, h₂, hl', hr]
  · linarith only [h, hl', hr, hy]

end HarmonicMap
