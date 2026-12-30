module

public import HarmonicMap.SixSphere.SelfLPScalar
public import HarmonicMap.SixSphere.SelfG16Moment
public import HarmonicMap.SixSphere.SelfTrialConstants
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The trace and constant terms on the last axis

III.5H.2 of `main.tex`. Use the scale in (G16) to
convert the displacement bound from the normalized
last axis to its squared singular value.
-/

public section

namespace HarmonicMap

/-- The comparison (LP) at the reference radius and the exact trial constant. -/
theorem self_lp_bound {s ℓ ε l : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hw : (1 - s) / s ≤ 0.044) (hℓ : 0 ≤ ℓ) (hℓ' : ℓ ≤ 0.10) (hl : l = s * ℓ)
    (he : 0 ≤ ε) (he' : ε ≤ 0.01465 + 0.040 * ℓ) (b : ℝ) :
    let M := 75 * Real.pi / 256
    let H := 396203 / 5600 - 9226893 / 409600 * Real.pi
    let p := 52 * b / 6.85
    0.00882 - 0.0012 * p ^ 2 - 0.18 * b ^ 2 - 0.014 * l ≤
      -H - 40 * ε ^ 2 / M - 1.30 * (1 + 7.90 * p ^ 2 + 27 * l) * (ε / M) ^ 2 +
        4.39 * ε * l := by
  intro M H p
  have h₀ : 1 ≤ 1.044 * s := by
    linarith only [(div_le_iff₀ hs).mp hw]
  have h₁ : ℓ ≤ 1.044 * l := by
    rw [hl]
    linarith only [mul_le_mul_of_nonneg_right h₀ hℓ]
  have h₂ : l ≤ 0.10 := by
    rw [hl]
    linarith only [mul_le_mul_of_nonneg_right hs' hℓ, hℓ']
  have hH : H ≤ -0.0188 := by
    obtain ⟨-, -, -, -, eq, h⟩ := self_trial_comparison
    exact eq.symm.le.trans h.le
  exact self_lp_scalar self_radial_reference_bounds.1.le hH he
    (by linarith only [he', hℓ']) (by linarith only [he', h₁])
    (by rw [hl]; exact mul_nonneg hs.le hℓ) h₂ (b := b) rfl

end HarmonicMap
