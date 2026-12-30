module

public import HarmonicMap.Defs.SelfAKEven
public import HarmonicMap.SixSphere.SelfAKEvenMeridian
public import HarmonicMap.SixSphere.SelfAKFrame
public import HarmonicMap.SixSphere.SelfGapEvenMean
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic.NormNum

/-!
# Weighted derivatives of the three deviations

III.5A.3 of `main.tex`. Apply a fixed linear map before subtracting a constant mean.
The even projection preserves evenness after this translation.
-/

open MeasureTheory Metric Set Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The derivative law for a projection of an even matrix profile, after centering. -/
theorem self_ak_center_derivative {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : 𝕄 →L[ℝ] V) (v : V) {f D : ℝ → 𝕄} (cf : ContinuousOn f (Icc (-1) 1))
    (cD : ContinuousOn D (Icc (-1) 1)) (he : ∀ t, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let g := fun t => L (f t) - v
    let G := fun t => L (D t)
    ContinuousOn g (Icc (-1) 1) ∧ ContinuousOn G (Icc (-1) 1) ∧
      (∀ t ∈ Icc (-1) 1, g (-t) = g t) ∧
      ∀ t ∈ Ioo (-1) 1, HasDerivAt g ((1 - t ^ 2)⁻¹ • G t) t := by
  intro g G
  refine ⟨(L.continuous.comp_continuousOn cf).sub continuousOn_const,
    L.continuous.comp_continuousOn cD, fun t _ => ?_, fun t ht => ?_⟩
  · unfold g
    rw [he]
  · have h := (L.hasFDerivAt.comp_hasDerivAt t (hd t ht)).sub_const v
    unfold G
    rw [← L.map_smul]
    exact h

/-- The trace part of (AX6) after removal of its radius-weighted mean. -/
theorem self_ak_gap_trace (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f ((1 - t ^ 2)⁻¹ • D t) t) :
    let ρ := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    (∫ t, r t * f t ∂ρ) = 0 →
      (∫ t, (50.2 + 13.5 * s t) * f t ^ 2 ∂ρ) ≤ ∫ t, (6.3536 + 1.14 * s t) * D t ^ 2 ∂ρ := by
  intro ρ s r hm
  have hd' (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : HasDerivAt f (D t / (1 - t ^ 2)) t := by
    rw [div_eq_inv_mul]
    exact hd t ht
  have h := (self_gap_even a ha hf hD he hd' (le_refl _)).2.2.1
  change (∫ t, (50.2 + 13.5 * s t) *
      (f t - (∫ z, r z * f z ∂ρ) / (75 * Real.pi / 256)) ^ 2 ∂ρ) ≤ _ at h
  rw [hm, zero_div] at h
  simpa only [sub_zero] using h

end HarmonicMap
