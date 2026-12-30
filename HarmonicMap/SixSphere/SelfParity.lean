module

public import HarmonicMap.SixSphere.ExteriorTail

/-!
# III.1.5. The linear component in (D1)

The estimates for the odd residual and the linear contraction are in
`angular_energy_estimates`. Here we identify the lowered quadratic itself.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

/-- III.1.5 (D1), `d₂⁻ = d₁ - fₘ`. The degree-one projection of the mean term represents
the linear function `fₘ = V · ū` almost everywhere. -/
theorem harmonicProj_one_evenContraction_sub_mean {k : ℕ} {u : 𝔼 6 → 𝔼 k}
    (hu : IsSmoothLink 6 k u) :
    harmonicProj 6 1 (fun ξ => ⟪normalizedHarmonic u ξ, harmonicPart u 2 ξ⟫)
      = harmonicProj 6 1 (fun ξ => evenContraction u ξ)
        - harmonicProj 6 1 (fun ξ => ⟪normalizedHarmonic u ξ, sphereAverage u⟫) ∧
    harmonicProj 6 1 (fun ξ => ⟪normalizedHarmonic u ξ, sphereAverage u⟫)
      =ᵐ[sphereMeasure (𝔼 6)] fun ξ => ⟪normalizedHarmonic u ξ, sphereAverage u⟫ := by
  obtain ⟨v, hv, hvξ, -⟩ := exists_linear_mem (d := 6)
    ((normalizedHarmonic u).adjoint (sphereAverage u))
  have hm : (fun ξ : sphere (0 : 𝔼 6) 1 => ⟪normalizedHarmonic u ξ, sphereAverage u⟫)
      =ᵐ[sphereMeasure (𝔼 6)] v := by
    filter_upwards [hvξ] with ξ hξ
    rw [hξ, ContinuousLinearMap.adjoint_inner_right]
  constructor
  · have cV : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => normalizedHarmonic u ξ :=
      (normalizedHarmonic u).continuous.comp continuous_subtype_val
    have hp : MemLp (fun ξ : sphere (0 : 𝔼 6) 1 => evenContraction u ξ) 2
        (sphereMeasure (𝔼 6)) :=
      memLp_of_continuous_sphere (cV.inner (continuous_evenPart_sphere hu))
    have h := harmonicProj_linear_combo (j := 1) 1 (-1) hp.coeFn_toLp.symm hm
    rw [← (harmonicProj_one_even_sub_mean hu (normalizedHarmonic u)).1]
    simpa only [evenContraction, sub_eq_add_neg, inner_add_right, inner_neg_right, one_mul,
      neg_one_mul, one_smul, neg_one_smul] using h
  · rw [harmonicProj_of_ae_eq hm, Submodule.starProjection_eq_self_iff.mpr hv]
    exact hm.symm

end HarmonicMap
