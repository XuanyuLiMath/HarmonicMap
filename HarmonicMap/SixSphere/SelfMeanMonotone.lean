module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reduction of the mean estimate to zero mean

III.1.8, `main.tex` lines 6179–6198. Separate the term `27 t e` before
varying `w`. This allows the comparison with the endpoint using only the
bound on `z`, even without a bound on `z (1 + 6 e)`.
-/

public section

namespace HarmonicMap

private theorem self_mean_factor {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 2.323) :
    let A := 10.666 - 1.6 / (1 - 0.241 * z)
    0 ≤ A ∧ 1.75 * A ≤ 23.70 * (1 - 37 * z / 216) := by
  have h : 0 < 1 - 0.241 * z := by linarith only [hz']
  dsimp only
  constructor
  · rw [sub_nonneg, div_le_iff₀ h]
    linarith only [hz']
  · apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_left _ h
    linarith only [hz, sq_nonneg (z - 2.7), div_mul_cancel₀ (1.6 : ℝ) h.ne']

/-- **III.1.8, (MM)**. The row I expression is bounded below by its
zero-mean endpoint with the coefficient of `z` rounded down. -/
theorem self_mean_monotone {z e w : ℝ} (hz : 0 ≤ z) (hz' : z ≤ 2.323)
    (he : 0 ≤ e) (hw : 0 ≤ w) (hw' : w ≤ z * (1 / 8 + 1.75 * e)) (d : ℝ) :
    let t := z / (1 + w)
    let g := t / (1 - 8 * t / 27)
    5.45 - 0.806 * d + z * (-3.81 + (10.666 - 1.6 / (1 - 0.241 * z)) /
      (1 - 37 * z / 216) - 4.5 / (1 + z / 8)) ≤
      5.45 - 0.806 * d - 0.134 * z - 29.403 * w + (10.666 - 1.6 / (1 - 0.241 * z)) * g
        + (80 + 23.70 * g) * z * e - 4.5 * t * (1 + 6 * e) := by
  intro t g
  let A := 10.666 - 1.6 / (1 - 0.241 * z)
  let W := z * (1 / 8 + 1.75 * e)
  have hze := mul_nonneg hz he
  have hp : 0 < 1 + w := by linarith only [hw]
  have ht : 0 ≤ t := div_nonneg hz hp.le
  have ht' : t ≤ z := div_le_self hz (le_add_of_nonneg_right hw)
  have htz : t * (1 + w) = z := div_mul_cancel₀ _ hp.ne'
  have h₁ : 0 < 1 - 37 * z / 216 := by linarith only [hz']
  have h₂ : 0 < 1 + w - 8 * z / 27 := by linarith only [hz', hw]
  have hg : g = z / (1 + w - 8 * z / 27) := by
    have h₃ : 0 < 1 - 8 * t / 27 := by linarith only [ht', hz']
    unfold g
    rw [eq_div_iff h₂.ne', div_mul_eq_mul_div, div_eq_iff h₃.ne']
    linarith only [htz]
  -- After clearing denominators, the gain in the multiplier covers the change in g.
  have gain : z * (A / (1 - 37 * z / 216)) ≤ A * g + 23.70 * g * z * e := by
    obtain ⟨ha, hb⟩ := self_mean_factor hz hz'
    have h : A / (1 - 37 * z / 216) ≤ (A + 23.70 * z * e) / (1 + w - 8 * z / 27) := by
      apply (div_le_div_iff₀ h₁ h₂).mpr
      unfold A
      linarith only [mul_le_mul_of_nonneg_left hw' ha, mul_le_mul_of_nonneg_right hb hze]
    refine (mul_le_mul_of_nonneg_left h hz).trans_eq ?_
    rw [hg]
    ring
  -- Replacing w by W can increase t's contribution by at most 4.5 z (W - w).
  have hgap : 0 ≤ W - w := sub_nonneg.mpr hw'
  have cost : t ≤ z / (1 + z / 8) + 2.323 * (W - w) := by
    rw [← sub_le_iff_le_add, le_div_iff₀ (by linarith only [hz] : 0 < 1 + z / 8)]
    have h₃ : z / 8 ≤ W := by unfold W; linarith only [hze]
    linarith only [htz, mul_le_mul_of_nonneg_left h₃ ht,
      mul_le_mul_of_nonneg_right (ht'.trans hz') hgap, mul_nonneg hz hgap]
  have heq : z * (4.5 / (1 + z / 8)) = 4.5 * (z / (1 + z / 8)) := by ring
  unfold W at cost hgap
  unfold A at gain
  linarith only [hz, hze, hgap, cost, gain, heq, mul_le_mul_of_nonneg_right ht' he]

end HarmonicMap
