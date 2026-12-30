module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Strong mean coefficients in (FI10)

III.7A.2 of `main.tex`. The affine branch of the maximum gives a
uniform lower bound for the denominator. For the upper estimate on
the mixed coefficient we split the interval at 0.16.
-/

public section

namespace HarmonicMap

/-- The denominator and four coefficient estimates in the strong mean comparison. -/
theorem self_mv_bounds (m : ℝ) (hm : 0 ≤ m) (hm' : m ≤ 0.243) :
    let c := max (40 * m - 6.72) 0
    let D := 10.92 - 38.62 * m + (1 - m) * c
    let K := 3.38 + (32.5 - 353.44375 / D) * m ^ 2
    0 < D ∧ 2.04 * (1 - m) ≤ 23 / 14 + 0.4 * K ∧
    23 / 14 + 0.4 * K ≤ 3.60 * (1 - m) ∧ -0.28 * (1 - m) ≤ K ∧
    1.31 * (1 - m) ≤ 0.90 + 23 / 70 + 3.38 / 25 + (1.30 - 5.335 ^ 2 / D) * m ^ 2 := by
  intro c D K
  have hm₂ := mul_le_mul_of_nonneg_left hm' hm
  have hd : 3.80 < D := by
    have hc : 40 * m - 6.72 ≤ c := le_max_left _ _
    unfold D
    linarith only [hm', hm₂, mul_le_mul_of_nonneg_left hc (by linarith only [hm'] : 0 ≤ 1 - m)]
  have hp : 0 < D := by linarith only [hd]
  have hK : 3.38 - 60.52 * m ^ 2 ≤ K := by
    have h : 353.44375 / D ≤ 93.02 := (div_le_iff₀ hp).2 (by linarith only [hd])
    unfold K
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg m)]
  refine ⟨hp, ?_, ?_, ?_, ?_⟩
  · linarith only [hK, hm₂, hm']
  · unfold K
    rcases le_total m 0.16 with hl | hr
    · have hD : D ≤ 10.92 := by
        unfold D c
        rw [max_eq_right (by linarith only [hl] : 40 * m - 6.72 ≤ 0)]
        linarith only [hm]
      have h : 32 ≤ 353.44375 / D := (le_div_iff₀ hp).2 (by linarith only [hD])
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg m), hm₂, hl]
    · have hD : D ≤ 4.75 := by
        unfold D c
        rcases max_choice (40 * m - 6.72) 0 with hc | hc <;> rw [hc]
        · linarith only [sq_nonneg (m - 0.10), hm']
        · linarith only [hr]
      have h : 74 ≤ 353.44375 / D := (le_div_iff₀ hp).2 (by linarith only [hD])
      linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg m), sq_nonneg (m - 0.11), hm]
  · linarith only [hK, hm₂, hm']
  · have h : 5.335 ^ 2 / D ≤ 7.50 := (div_le_iff₀ hp).2 (by linarith only [hd])
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg m), hm₂, hm']

end HarmonicMap
