module

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integration of the high angular energies

III.5B.2–4 of `main.tex`. Summability of the integrated nonnegative
terms gives absolute convergence on almost every latitude.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace HarmonicMap

/-- The series of angular energies is integrable and may be integrated termwise. -/
theorem self_hr_integral {ν : Measure ℝ} {L : ℕ → ℝ → ℝ}
    (hi : ∀ i, Integrable (L i) ν ∧ (∀ᵐ z ∂ν, 0 ≤ L i z))
    (hs : Summable (fun i => ∫ z, L i z ∂ν)) :
    (∀ᵐ z ∂ν, Summable (fun i => L i z)) ∧
    Integrable (fun z => ∑' i, L i z) ν ∧
    (∫ z, ∑' i, L i z ∂ν) = ∑' i, ∫ z, L i z ∂ν := by
  have hm (i : ℕ) : AEStronglyMeasurable (L i) ν := (hi i).1.1
  have he (i : ℕ) : (∫⁻ z, ‖L i z‖ₑ ∂ν) = ‖∫ z, L i z ∂ν‖ₑ := by
    rw [← eNorm_integral_norm_eq_lintegral_eNorm (hi i).1]
    have h : (fun z => ‖L i z‖) =ᵐ[ν] L i :=
      (hi i).2.mono fun _ hz => Real.norm_of_nonneg hz
    rw [integral_congr_ae h]
  have ht : (∑' i, ∫⁻ z, ‖L i z‖ₑ ∂ν) ≠ ∞ := by
    rw [funext he]
    exact tsum_eNorm_ne_top_iff_summable_norm.mpr hs.norm
  refine ⟨?_, ⟨?_, ?_⟩, integral_tsum hm ht⟩
  · rw [← lintegral_tsum (fun i => (hm i).eNorm)] at ht
    filter_upwards [ae_lt_top' (AEMeasurable.tsum (fun i => (hm i).eNorm)) ht] with z hz
    exact (tsum_eNorm_ne_top_iff_summable_norm.mp hz.ne).of_norm
  · exact (AEMeasurable.tsum (fun i => (hm i).aemeasurable)).aestronglyMeasurable
  · rw [hasFiniteIntegral_iff_eNorm]
    rw [← lintegral_tsum (fun i => (hm i).eNorm)] at ht
    exact lt_of_le_of_lt (lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm) ht.lt_top

end HarmonicMap
