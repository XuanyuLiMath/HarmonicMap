module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Degree-two budgets for comparisons A and B

III.1.10, `main.tex` lines 7050–7065 and 7077–7083. In B translate
the height by the slope of its upper chord before clearing the
denominator. Both conclusions retain the quadratic mass as a factor.
-/

public section

namespace HarmonicMap

/-- The coefficient in comparison A covers the entire quadratic cost. -/
theorem self_a_budget {d H θ q : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.36)
    (hH : 0.4072 ≤ H) (hH' : H ≤ 0.479) (hq : 0 ≤ q) (hθ : 0.04 * q ≤ θ * q) :
    0 ≤ (5.81 - 10 * H + 1.44 * θ - 0.40 * d -
      107 * (0.098 * d + 0.036) / (12 * H + 2.74 - 0.60 * d)) * q := by
  have hI : d ∈ Set.Icc (0 : ℝ) 0.36 := ⟨hd, hd'⟩
  have h : 107 * (0.098 * d + 0.036) / (12 * H + 2.74 - 0.60 * d) ≤
      5.81 - 10 * H + 1.44 * 0.04 - 0.40 * d := by
    rw [div_le_iff₀ (by linarith only [hH, hI.2])]
    linarith only [hH', hd', sq_nonneg (d - 0.36),
      mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hH'),
      mul_nonneg (sub_nonneg.mpr hH') (sub_nonneg.mpr hd')]
  linarith only [hθ, mul_le_mul_of_nonneg_right h hq]

/-- The possible loss in comparison B is bounded by the chord through the
two endpoint budgets, including the case of zero quadratic mass. -/
theorem self_b_budget {z d H θ q : ℝ} (hz : 0.50 ≤ z) (hz' : z ≤ 0.56)
    (hd : 0 ≤ d) (hd' : d ≤ 0.335) (hH : 0.6094 ≤ H)
    (hH' : H ≤ 0.6975 + 0.20 * (z - 0.50)) (hq : 0 ≤ q) (hθ : 0.07 * q ≤ θ * q) :
    -((0.03 + 2 * (z - 0.50)) * q) ≤
      (7.935 - 10 * H + 1.84 * θ - 0.345 * d -
        166.5 * (0.098 * d + 0.036) / (12 * H + 3.38 - 0.54 * d)) * q := by
  let Y := H - 0.20 * (z - 0.50)
  have hy : 0.5974 ≤ Y := by unfold Y; linarith only [hH, hz']
  have hy' : Y ≤ 0.6975 := by unfold Y; linarith only [hH']
  have hp : 0 < 12 * Y + 3.38 - 0.54 * d := by linarith only [hy, hd']
  have h : 166.5 * (0.098 * d + 0.036) / (12 * H + 3.38 - 0.54 * d) ≤
      7.935 - 10 * Y + 1.84 * 0.07 - 0.345 * d + 0.03 := by
    apply le_trans (div_le_div_of_nonneg_left (by linarith only [hd]) hp
      (by unfold Y; linarith only [hz]))
    rw [div_le_iff₀ hp]
    linarith only [hy', hd', sq_nonneg (d - 0.335),
      mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy'),
      mul_nonneg (sub_nonneg.mpr hy') (sub_nonneg.mpr hd')]
  unfold Y at h
  linarith only [hθ, mul_le_mul_of_nonneg_right h hq]

end HarmonicMap
