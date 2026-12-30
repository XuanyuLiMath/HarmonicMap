module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The unsquared mean cost in row II

III.1.8, `main.tex` lines 6498–6507. Use the comparison for every positive
Young parameter to recover the square root estimate, including zero mean.
-/

open scoped Real

public section

namespace HarmonicMap

/-- The row II variance estimate, with `q` the full centered even mass. -/
theorem self_mean_optimum {F L W d q R e : ℝ} (hw : W ≤ 25.74) (hw0 : 0 ≤ W)
    (hd : 0 ≤ d) (hq : 0 ≤ q) (hv : 8 * q ≤ R) (he : 0 ≤ e)
    (h : ∀ σ : ℝ, 0 < σ → F ≤ L + σ * e + W ^ 2 * (0.022 * d) / (4 * σ) * q) :
    F ≤ L + 1.35 * √(d * R * e) := by
  rw [← sub_le_iff_le_add']
  rcases le_or_gt (F - L) 0 with hgap | hgap
  · exact hgap.trans (by positivity)
  let P := W ^ 2 * (0.022 * d) * q
  have hP : 0 ≤ P := by unfold P; positivity
  have cost (σ : ℝ) (hσ : 0 < σ) : 4 * σ * (F - L) ≤ 4 * σ ^ 2 * e + P := by
    have hc := h σ hσ
    rw [div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)] at hc
    unfold P
    linarith only [hc]
  have hsq : (F - L) ^ 2 ≤ P * e := by
    rcases he.eq_or_lt with hzero | he'
    · subst e
      have hc := cost ((P + 1) / (4 * (F - L))) (by positivity)
      have hcancel := div_mul_cancel₀ (P + 1) (by positivity : 4 * (F - L) ≠ 0)
      linarith only [hcancel, hc]
    · let σ := (F - L) / (2 * e)
      have hc := cost σ (by unfold σ; positivity)
      have hσ : σ * (2 * e) = F - L := div_mul_cancel₀ _ (by positivity)
      rw [← hσ] at hc ⊢
      linarith only [mul_le_mul_of_nonneg_right hc he]
  have hR : 0 ≤ R := le_trans (by positivity) hv
  refine le_of_sq_le_sq (hsq.trans ?_) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  unfold P
  have hn := mul_nonneg hq (mul_nonneg hd he)
  linarith only [hn, mul_le_mul_of_nonneg_right hv (mul_nonneg hd he),
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw0 hw 2) hn]

end HarmonicMap
