module

public import HarmonicMap.Sphere.RoundHarmonics
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Calculus.HomExt

open MeasureTheory Metric
open scoped RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {e : OrthonormalBasis (Fin 7) ℝ (EuclideanSpace ℝ (Fin 7))}

/-- Component form of the first-harmonic moment: `(A w (e_i))_α = 7 ∫ ⟨ξ, e_i⟩ (w ξ)_α`. -/
theorem firstHarmonic_comp {w : 𝔼 6 → 𝔼 k}
    (hw : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => w (ξ : 𝔼 6)) (i : Fin 7) (α : Fin (k + 1)) :
    (firstHarmonic w (e i)) α
      = 7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * (w (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) := by
  have h7 : (Module.finrank ℝ (𝔼 6) : ℝ) = 7 := by rw [finrank_euclideanSpace_fin]; norm_num
  have hcf : Continuous (fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), e i⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have hint : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪(ξ : 𝔼 6), e i⟫ • w (ξ : 𝔼 6))
      (sphereMeasure (𝔼 6)) :=
    integrable_sphere_of_continuous 6 _ (hcf.smul hw)
  have hcomm : (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ)
        (∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ • w (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)))
      = ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * (w (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6)) := by
    rw [← ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj α) hint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    show (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ) (⟪(ξ : 𝔼 6), e i⟫ • w (ξ : 𝔼 6))
      = ⟪(ξ : 𝔼 6), e i⟫ * (w (ξ : 𝔼 6)) α
    simp only [map_smul, EuclideanSpace.coe_proj, smul_eq_mul]
  rw [firstHarmonic_apply w hw (e i), h7]
  show (EuclideanSpace.proj α : 𝔼 k →L[ℝ] ℝ)
      ((7 : ℝ) • ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ • w (ξ : 𝔼 6) ∂(sphereMeasure (𝔼 6)))
    = 7 * ∫ ξ, ⟪(ξ : 𝔼 6), e i⟫ * (w (ξ : 𝔼 6)) α ∂(sphereMeasure (𝔼 6))
  rw [map_smul, hcomm, smul_eq_mul]

end HarmonicMap
