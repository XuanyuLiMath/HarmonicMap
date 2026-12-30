module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The coefficient of the combined weight after (FR2)

III.7C.4 of `main.tex`. Substitute the lower endpoint in the
increasing quadratic in t, then collect the terms containing w.
-/

public section

namespace HarmonicMap

/-- The combined coefficient of R + L is at least the weight used in (FR5). -/
theorem self_mn_factor {p g b w t : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g)
    (hb : b ≤ p) (hw : 0 ≤ w) (hw' : w ≤ 1.734)
    (ht : (1 + 0.28 * p + 0.04 * p ^ 2) *
      (g + (0.05 + 0.19 * p ^ 2) + 0.08 * w) ≤ t) (ht' : t ≤ 2.71) :
    let h := 1 + 0.28 * p + 0.04 * p ^ 2
    let δ := 0.05 + 0.19 * p ^ 2
    (1.20 - 0.20 * g) * w + 7.12 * h * (g + δ) - 0.70 * h ^ 2 * (g + δ) ^ 2 ≤
      (0.767 - 0.246 * b) * w + 7.12 * t - 0.70 * t ^ 2 := by
  intro h δ
  have hp₂ : p ^ 2 ≤ 1 := by nlinarith only [hp, hp']
  have hh : 0 ≤ h := by unfold h; linarith only [hp, sq_nonneg p]
  have hh' : h ≤ 1.32 := by unfold h; linarith only [hp', hp₂]
  have hδ : 1.4 * δ + 0.056 * w ≤ 0.448 := by unfold δ; linarith only [hp₂, hw']
  have h₁ : 6.52864 ≤ 7.12 - h * (1.4 * δ + 0.056 * w) := by
    linarith only [mul_le_mul_of_nonneg_left hδ hh, hh']
  have h₂ : 1.20 ≤ 0.767 - 0.246 * b + 0.08 * h * 6.52864 := by
    unfold h
    linarith only [hb, hp', sq_nonneg (1 - p)]
  have h₃ : 0.112 * h ^ 2 ≤ 0.20 := by nlinarith only [hh, hh']
  have hc : 1.20 - 0.20 * g ≤ 0.767 - 0.246 * b +
      0.08 * h * (7.12 - 1.4 * h * (g + δ) - 0.056 * h * w) := by
    linarith only [h₂, mul_le_mul_of_nonneg_left h₁ hh, mul_le_mul_of_nonneg_right h₃ hg]
  change h * (g + δ + 0.08 * w) ≤ t at ht
  have hm : 0 ≤ 7.12 - 0.70 * (t + h * (g + δ + 0.08 * w)) := by linarith only [ht, ht']
  linarith only [mul_nonneg (sub_nonneg.mpr ht) hm, mul_le_mul_of_nonneg_right hc hw]

end HarmonicMap
