module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The reserve for the mean coefficient

III.7A.1 of `main.tex`. Multiply by the positive weak remainder.
One square controls the product of the two weak masses.
-/

public section

namespace HarmonicMap

private theorem mh_cubic {l : ℝ} (hl' : l ≤ 0.10) :
    0 ≤ 2.2 * (0.046 + 0.78 * l) - 3.8125 * l * (1 - 1.63 * l) ^ 2 := by
  linarith only [mul_le_mul_of_nonneg_right hl' (sq_nonneg l),
    sq_nonneg l, sq_nonneg (l - 2.0965 / (2 * 11.41))]

/-- Upper bound on χ and lower bound on the net coefficient in (6B.2). -/
theorem self_mh_chi {l y r R J : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10)
    (hy : 0 ≤ y) (hr : 0 ≤ r) (hR : 0 ≤ R) (hj : J ≤ 0.11030 * r)
    (h : r + R ≤ 0.954 - 0.228 * y - 0.241 * (10 * l)) :
    let d := 1 - 1.63 * l - R
    let χ := 62.5 ^ 2 * J / (4 * 107.8 * d)
    0 < d ∧ χ ≤ r / d ∧ 0.5016 * y ≤ 2.2 - 2.2 * χ - 15.25 * l * R := by
  intro d χ
  have hd : 0 < d := by unfold d; linarith only [h, hy, hr, hl]
  have hb : χ * d ≤ r := by
    have he : χ * (4 * 107.8 * d) = 62.5 ^ 2 * J := div_mul_cancel₀ _ (by positivity)
    linarith only [he, hj, hr]
  refine ⟨hd, (le_div_iff₀ hd).mpr hb, ?_⟩
  have hp : R * d ≤ (1 - 1.63 * l) ^ 2 / 4 := by
    unfold d
    linarith only [sq_nonneg (R - (1 - 1.63 * l) / 2)]
  have he : 0.046 + 0.78 * l + 0.228 * y ≤ d - χ * d := by
    have h₁ : 0.046 + 0.78 * l + 0.228 * y ≤ d - r := by unfold d; linarith only [h]
    linarith only [h₁, hb]
  have hd' : d ≤ 1 := by unfold d; linarith only [hl, hR]
  apply le_of_mul_le_mul_right _ hd
  linarith only [he, mul_le_mul_of_nonneg_left hp hl, mh_cubic hl',
    mul_le_mul_of_nonneg_left hd' hy]

end HarmonicMap
