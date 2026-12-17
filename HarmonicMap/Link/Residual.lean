module

public import HarmonicMap.Defs.LinkResidual
public import HarmonicMap.Link.EqAll
public import HarmonicMap.Sphere.Defect
public import HarmonicMap.Sphere.FirstMoment
public import HarmonicMap.Sphere.SpectralGap

/-!
# The components of the higher harmonics of a link

`main.tex` lines 455–467, 511–515 and 740–746: the components `b · w` of `w = u - ū - A ξ`, their
mass and excess, the height energy `T_i`, and the mass of the link in the hyperplane `⊥ ū`. All
statements are for every `d`, `k`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d k : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}

/-- The components of `w` are smooth. -/
theorem contDiffOn_homExt_inner_linkResidual (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ContDiffOn ℝ ∞ (homExt fun ζ => ⟪b, linkResidual u ζ⟫)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- The components of `w` have no harmonics of degree zero and one. -/
theorem inner_linkResidual_moments (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    (∫ ξ, ⟪b, linkResidual u ξ⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) ∧
      ∀ a : EuclideanSpace ℝ (Fin (d + 1)),
        ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • ⟪b, linkResidual u ξ⟫
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  sorry

/-- `ρ_i ≥ 0`. -/
theorem residualMass_nonneg (b : EuclideanSpace ℝ (Fin (k + 1))) : 0 ≤ residualMass u b :=
  integral_nonneg fun _ => sq_nonneg _

/-- `f_i ≥ 0`: the spectral gap for `b · w` (`main.tex` line 468). -/
theorem residualExcess_nonneg (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) : 0 ≤ residualExcess u b := by
  obtain ⟨h0, h1⟩ := inner_linkResidual_moments hu b
  have h := spectral_gap_scalar d _ (contDiffOn_homExt_inner_linkResidual hu b) h0 h1
  rw [residualExcess, residualMass, finrank_euclideanSpace_fin, sub_nonneg]
  push_cast
  simpa only [Real.norm_eq_abs, sq_abs] using h

/-- `∑ ρ_i = ρ`: the mass of `w` over an orthonormal target basis. -/
theorem sum_residualMass {ι : Type*} [Fintype ι] (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ∑ i, residualMass u (b i)
      = ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- `∑ f_i = f` (`main.tex` lines 453 and 459): the excess of `w` over an orthonormal target basis
is `E - d s - 2 (d + 1) ∫ |w|²`, where `s = ∫ |A ξ|²`. -/
theorem sum_residualExcess {ι : Type*} [Fintype ι] (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ∑ i, residualExcess u (b i)
      = (∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - (d : ℝ) * (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - 2 * ((d : ℝ) + 1) * ∫ ξ, ‖linkResidual u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

/-- The component `b · (u - ū)` splits into `b · A ξ` and `b · w`:
`∫ (b · (u - ū))² = |Aᵗ b|² / (d + 1) + ∫ (b · w)²`. -/
theorem integral_inner_sub_average_sq (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, ⟪b, u ξ - sphereAverage u⟫ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ‖ContinuousLinearMap.adjoint (firstHarmonic u) b‖ ^ 2 / ((d : ℝ) + 1)
        + residualMass u b := by
  sorry

/-- **The height energy** `T_i` of `eq:diagfive` (`main.tex` lines 511–513):
`∫ |∇u|² (b · u)² = d |Aᵗ b|² / (d + 1) + 2 (d + 1) ∫ (b · w)² + excess`. -/
theorem integral_gradNormSq_mul_inner_sq (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, gradNormSq (homExt u) ξ * ⟪b, u ξ⟫ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (d : ℝ) / (d + 1) * ‖ContinuousLinearMap.adjoint (firstHarmonic u) b‖ ^ 2
        + 2 * ((d : ℝ) + 1) * residualMass u b + residualExcess u b := by
  sorry

/-- **The mass in the hyperplane `⊥ m`** (`main.tex` lines 743–746): the degree-one part of the
projection of the link to `m^⊥` has at most the mass of the projection,
`|m|² ∫ |A ξ|² - |Aᵗ m|² / (d + 1) ≤ |m|² - ∫ ⟨m, u⟩²`. -/
theorem perp_mass_ge (hu : IsSmoothLink d k u) (m : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖m‖ ^ 2 * (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - ‖ContinuousLinearMap.adjoint (firstHarmonic u) m‖ ^ 2 / ((d : ℝ) + 1)
      ≤ ‖m‖ ^ 2 - ∫ ξ, ⟪m, u ξ⟫ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  sorry

end HarmonicMap
