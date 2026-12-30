module

public import Mathlib.MeasureTheory.Integral.Prod

/-!
# Combining the three integrations in the adjacent-degree identity

III.2B.3, `main.tex` lines 11124–11151. The target current vanishes
after integration on the cylinder, the radial divergence vanishes on
each meridian, and the two angular terms vanish on each slice.
-/

open MeasureTheory Filter

public section

namespace HarmonicMap

/-- Combine the two global terms with two angular cancellations in their original order. -/
theorem self_adjacent_collect {Ω : Type*} [MeasurableSpace Ω]
    {ν : Measure ℝ} {σ : Measure Ω} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {Z H I A : ℝ × Ω → ℝ} {θ : Ω → ℝ} (d P : ℝ → ℝ)
    (iZ : Integrable Z (ν.prod σ)) (iH : Integrable H (ν.prod σ)) (iθ : Integrable θ σ)
    (hZ : (∫ t, ∫ w, Z (t, w) ∂σ ∂ν) = 0)
    (hH : ∀ w, (∫ t, H (t, w) ∂ν) = 0)
    (hI : ∀ᵐ t ∂ν, Integrable (fun w => I (t, w)) σ ∧ (∫ w, I (t, w) ∂σ) = 0)
    (hθ : (∫ w, θ w ∂σ) = 0)
    (hA : ∀ᵐ t ∂ν, ∀ w, A (t, w) =
      -Z (t, w) - H (t, w) + 2 * d t * I (t, w) - (8 * d t - P t) * θ w) :
    (∀ᵐ t ∂ν, Integrable (fun w => A (t, w)) σ) ∧
    Integrable (fun t => ∫ w, A (t, w) ∂σ) ν ∧ (∫ t, ∫ w, A (t, w) ∂σ ∂ν) = 0 := by
  have iz := iZ.integral_prod_left
  have ih := iH.integral_prod_left
  have he : (fun t => ∫ w, A (t, w) ∂σ) =ᵐ[ν]
      fun t => -(∫ w, Z (t, w) ∂σ) - ∫ w, H (t, w) ∂σ := by
    filter_upwards [hA, hI, iZ.prod_right_ae, iH.prod_right_ae] with t ha hi hz hh
    simp_rw [ha]
    have hv : Integrable (fun w => -Z (t, w) - H (t, w)) σ := hz.neg.sub hh
    have hz' : Integrable (fun w => -Z (t, w)) σ := hz.neg
    have hw : Integrable (fun w => -Z (t, w) - H (t, w) + 2 * d t * I (t, w)) σ :=
      hv.add (hi.1.const_mul _)
    rw [integral_sub hw (iθ.const_mul _),
      integral_add hv (hi.1.const_mul _), integral_sub hz' hh,
      integral_neg, integral_const_mul, integral_const_mul, hi.2, hθ,
      mul_zero, mul_zero, add_zero, sub_zero]
  have h₀ : (∫ t, ∫ w, H (t, w) ∂σ ∂ν) = 0 := by
    rw [← integral_prod _ iH, integral_prod_symm _ iH]
    simp only [hH, integral_zero]
  refine ⟨?_, (iz.neg.sub ih).congr he.symm, ?_⟩
  · filter_upwards [hA, hI, iZ.prod_right_ae, iH.prod_right_ae] with t ha hi hz hh
    simp_rw [ha]
    exact ((hz.neg.sub hh).add (hi.1.const_mul _)).sub (iθ.const_mul _)
  have iz' : Integrable (fun t => -(∫ w, Z (t, w) ∂σ)) ν := iz.neg
  rw [integral_congr_ae he, integral_sub iz' ih, integral_neg, hZ, h₀, neg_zero, sub_zero]

end HarmonicMap
