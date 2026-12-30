module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Separating the two variances for the weighted gap

III.2B.2, `main.tex` lines 11034–11038. Use the equatorial mean as
a trial center. The cost of moving from the mean of one slice to
this center is at most the mean squared radial change.
-/

open MeasureTheory

public section

namespace HarmonicMap

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Expansion of a square about any constant on a probability space. -/
theorem self_jc_variance {f : Ω → ℝ} (hf : Integrable f μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) (c : ℝ) :
    (∫ x, (f x - c) ^ 2 ∂μ) = (∫ x, f x ^ 2 ∂μ) - 2 * c * (∫ x, f x ∂μ) + c ^ 2 := by
  have he (x : Ω) : (f x - c) ^ 2 = f x ^ 2 - 2 * c * f x + c ^ 2 := by ring
  simp_rw [he]
  rw [integral_add (hf₂.sub' (hf.const_mul _)) (integrable_const _),
    integral_sub hf₂ (hf.const_mul _), integral_const_mul, integral_const,
    probReal_univ, one_smul]

/-- Compare a slice with its own mean and the equatorial values. -/
theorem self_jc_slice {f r : Ω → ℝ} (hf : Integrable f μ)
    (hf₂ : Integrable (fun x => f x ^ 2) μ) (hr : Integrable r μ)
    (hd : Integrable (fun x => (f x - r x) ^ 2) μ) :
    (∫ x, (f x - ∫ t, r t ∂μ) ^ 2 ∂μ) ≤
      (∫ x, (f x - ∫ t, f t ∂μ) ^ 2 ∂μ) + ∫ x, (f x - r x) ^ 2 ∂μ := by
  let c := (∫ x, f x ∂μ) - ∫ x, r x ∂μ
  have h₀ : 0 ≤ ∫ x, (f x - r x - c) ^ 2 ∂μ :=
    integral_nonneg fun _ => sq_nonneg _
  rw [self_jc_variance (hf.sub' hr) hd, integral_sub hf hr] at h₀
  rw [self_jc_variance hf hf₂, self_jc_variance hf hf₂]
  unfold c at h₀
  linarith only [h₀]

end HarmonicMap
