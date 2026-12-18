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

/-- The mean of a component. -/
theorem sphereAverage_inner (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    sphereAverage (fun ζ => ⟪b, u ζ⟫) = ⟪b, sphereAverage u⟫ := by
  rw [sphereAverage, sphereAverage, ← integral_inner (integrable_sphere_of_continuous d _
    (continuous_sphere_restrict hu.continuousOn))]

/-- The first harmonic of a component. -/
theorem firstHarmonic_inner (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) (y : EuclideanSpace ℝ (Fin (d + 1))) :
    firstHarmonic (fun ζ => ⟪b, u ζ⟫) y = ⟪b, firstHarmonic u y⟫ := by
  have hc : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ :=
    continuous_sphere_restrict hu.continuousOn
  have hy : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), y⟫ := continuous_subtype_val.inner continuous_const
  have I : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), y⟫ • u ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hy.smul hc)
  rw [firstHarmonic_apply _ ((continuous_const (y := b)).inner hc), firstHarmonic_apply _ hc,
    real_inner_smul_right, smul_eq_mul, ← integral_inner I]
  simp only [real_inner_smul_right, smul_eq_mul]

/-- `∫ ⟨b, L ξ⟩² = |Lᵗ b|² / (d + 1)` for a linear map `L`. -/
theorem integral_inner_CLM_sq
    (L : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, ⟪b, L ξ⟫ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ‖ContinuousLinearMap.adjoint L b‖ ^ 2 / ((d : ℝ) + 1) := by
  rw [← real_inner_self_eq_norm_sq, ← sphere_inner_moment]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  rw [ContinuousLinearMap.adjoint_inner_right, sq, real_inner_comm b]

/-- The components of `w` are smooth. -/
theorem contDiffOn_homExt_inner_linkResidual (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ContDiffOn ℝ ∞ (homExt fun ζ => ⟪b, linkResidual u ζ⟫)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- `w = u - ū - A ξ` has a smooth degree-0 extension (`u` and `A ξ` do, `ū` is constant), and
  -- taking the component `⟨b, ·⟩` is composition with the continuous linear map `innerSL ℝ b`.
  have hR : ContDiffOn ℝ ∞ (homExt (linkResidual u))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (hu.sub contDiffOn_const).sub
      (contDiffOn_homExt_of_contDiffOn (firstHarmonic u).contDiff.contDiffOn)
  exact contDiffOn_homExt_CLM_comp (innerSL ℝ b) hR

/-- The components of `w` have no harmonics of degree zero and one. -/
theorem inner_linkResidual_moments (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    (∫ ξ, ⟪b, linkResidual u ξ⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0) ∧
      ∀ a : EuclideanSpace ℝ (Fin (d + 1)),
        ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ • ⟪b, linkResidual u ξ⟫
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
  -- The vector residual `w = u - ū - A ξ` has no degree-0 or degree-1 moments
  -- (`firstHarmonic_residual_moments`); the scalar component `b · w` inherits this by pulling the
  -- continuous linear form `⟪b, ·⟫` through the integral.
  obtain ⟨h0, h1⟩ := firstHarmonic_residual_moments d u hu
  have hw_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
          - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))) :=
    ((continuous_sphere_restrict hu.continuousOn).sub continuous_const).sub
      ((firstHarmonic u).continuous.comp continuous_subtype_val)
  refine ⟨?_, fun a => ?_⟩
  · -- Degree 0: `∫ ⟪b, w⟫ = ⟪b, ∫ w⟫ = ⟪b, 0⟫ = 0`.
    simp only [linkResidual]
    rw [integral_inner (integrable_sphere_of_continuous d _ hw_cont) b, h0, inner_zero_right]
  · -- Degree 1: `∫ ⟪ξ, a⟫ • ⟪b, w⟫ = ⟪b, ∫ ⟪ξ, a⟫ • w⟫ = ⟪b, 0⟫ = 0`.
    simp only [linkResidual]
    have cont_inner : Continuous
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫) :=
      continuous_subtype_val.inner continuous_const
    have hint : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
            (u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
              - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))))
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (cont_inner.smul hw_cont)
    have key : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
            ⟪b, u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
              - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
          = ⟪b, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ •
              (u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
                - firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1))))⟫ :=
      fun ξ => by rw [real_inner_smul_right, smul_eq_mul]
    rw [integral_congr_ae (Filter.Eventually.of_forall key), integral_inner hint b, h1 a,
      inner_zero_right]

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
  -- Each component `(b i · w)²` is a continuous, hence integrable, function on the sphere.
  have hint : ∀ i : ι, Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪b i, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro i
    have hw : Continuous
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))) := by
      simp only [linkResidual]
      exact ((continuous_sphere_restrict hu.continuousOn).sub continuous_const).sub
        ((firstHarmonic u).continuous.comp continuous_subtype_val)
    exact integrable_sphere_of_continuous d
      (fun ξ => ⟪b i, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2)
      ((continuous_const.inner hw).pow 2)
  -- Swap the finite sum with the integral, then recognise the Parseval identity pointwise.
  simp only [residualMass]
  rw [← integral_finsetSum Finset.univ fun i _ => hint i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  exact b.sum_sq_inner_right (linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1))))

/-- Componentwise split of the Dirichlet density of a degree-0 extension over an arbitrary
orthonormal basis of the target: `∑ᵢ |∇ homExt ⟪bᵢ, g⟫|² = |∇ homExt g|²`. This generalizes
`gradNormSq_homExt_eq_sum_inner` (which is for `stdOrthonormalBasis`) to any orthonormal basis;
it is stated with the inner product on the left to match `residualExcess`. -/
private theorem gradNormSq_homExt_eq_sum_inner_basis {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (b : OrthonormalBasis ι ℝ F) (g : E → F) (x : E) (hx : DifferentiableAt ℝ (homExt g) x) :
    ∑ i, gradNormSq (homExt (fun y => ⟪b i, g y⟫)) x = gradNormSq (homExt g) x := by
  have hD : HasFDerivAt (homExt g) (fderiv ℝ (homExt g) x) x := hx.hasFDerivAt
  -- The `i`-th component is `homExt ⟪bᵢ, g ·⟫ = ⟪bᵢ, homExt g ·⟫` (definitionally), whose
  -- derivative at `x` sends `eⱼ` to `⟪bᵢ, D(homExt g)(x) eⱼ⟫` (the constant `bᵢ` contributes 0).
  have happ : ∀ i j,
      fderiv ℝ (homExt (fun y => ⟪b i, g y⟫)) x (stdOrthonormalBasis ℝ E j)
        = ⟪b i, fderiv ℝ (homExt g) x (stdOrthonormalBasis ℝ E j)⟫ := by
    intro i j
    have hconst : HasFDerivAt (fun _ : E => b i) (0 : E →L[ℝ] F) x := hasFDerivAt_const _ _
    have h : HasFDerivAt (homExt (fun y => ⟪b i, g y⟫)) _ x := hconst.inner ℝ hD
    rw [h.fderiv]
    simp
  -- Unfold `gradNormSq`, swap the order of summation and apply Parseval in the target.
  simp only [gradNormSq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← b.sum_sq_norm_inner_right (fderiv ℝ (homExt g) x (stdOrthonormalBasis ℝ E j))]
  exact Finset.sum_congr rfl fun i _ => by rw [happ i j]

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
  -- `w = u - ū - A ξ` has a smooth degree-0 extension off the origin.
  have hR : ContDiffOn ℝ ∞ (homExt (linkResidual u))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (hu.sub contDiffOn_const).sub
      (contDiffOn_homExt_of_contDiffOn (firstHarmonic u).contDiff.contDiffOn)
  -- Each component energy density is continuous off the origin, hence integrable on the sphere.
  have hint : ∀ i : ι, Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        gradNormSq (homExt fun ζ => ⟪b i, linkResidual u ζ⟫)
          (ξ : EuclideanSpace ℝ (Fin (d + 1))))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun i =>
    integrable_sphere_of_continuousOn d _
      ((contDiffOn_gradNormSq (contDiffOn_homExt_inner_linkResidual hu (b i))
        isOpen_compl_singleton).continuousOn)
  -- The sum of the component energies equals the vector energy of `w`, pointwise on the sphere,
  -- hence after integrating: `∑ᵢ ∫ |∇(bᵢ · w)|² = ∫ |∇w|²`.
  have hsum_energy : (∑ i, ∫ ξ, gradNormSq (homExt fun ζ => ⟪b i, linkResidual u ζ⟫) ξ
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∫ ξ, gradNormSq (homExt (linkResidual u)) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [← integral_finsetSum Finset.univ fun i _ => hint i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    have hx : (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := ne_zero_of_mem_unit_sphere ξ
    have hdiff : DifferentiableAt ℝ (homExt (linkResidual u)) (↑ξ) :=
      (hR.differentiableOn (by simp)).differentiableAt
        (isOpen_compl_singleton.mem_nhds (by simpa using hx))
    exact gradNormSq_homExt_eq_sum_inner_basis b (linkResidual u) (↑ξ) hdiff
  -- Orthogonal energy split `∫ |∇u|² = d ∫ ‖A ξ‖² + ∫ |∇w|²` (`energy_split_firstHarmonic`,
  -- read with `homExt (linkResidual u)` for its residual term, which is definitionally equal).
  have hsplit : (∫ ξ, gradNormSq (homExt u) ξ
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (d : ℝ) * (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ∫ ξ, gradNormSq (homExt (linkResidual u)) ξ
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    energy_split_firstHarmonic d u hu
  -- Mass split `∑ᵢ ρᵢ = ∫ ‖w‖²` (`sum_residualMass`).
  have hmass := sum_residualMass hu b
  -- Expand `∑ᵢ residualExcess` into the two sums and substitute the three identities.
  simp only [residualExcess]
  rw [Finset.sum_sub_distrib, hsum_energy, ← Finset.mul_sum, hmass, finrank_euclideanSpace_fin,
    hsplit]
  push_cast
  ring

/-- The component `b · (u - ū)` splits into `b · A ξ` and `b · w`:
`∫ (b · (u - ū))² = |Aᵗ b|² / (d + 1) + ∫ (b · w)²`. -/
theorem integral_inner_sub_average_sq (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, ⟪b, u ξ - sphereAverage u⟫ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ‖ContinuousLinearMap.adjoint (firstHarmonic u) b‖ ^ 2 / ((d : ℝ) + 1)
        + residualMass u b := by
  -- Unfold the residual mass `ρ = ∫ (b · w)²` so everything is an integral.
  simp only [residualMass]
  -- The two scalar fields `b · A ξ` and `b · w ξ` are continuous on the (compact) sphere.
  have hAcont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))) :=
    (firstHarmonic u).continuous.comp continuous_subtype_val
  have hwcont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))) := by
    simp only [linkResidual]
    exact ((continuous_sphere_restrict hu.continuousOn).sub continuous_const).sub hAcont
  have hPcont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫) :=
    continuous_const.inner hAcont
  have hQcont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫) :=
    continuous_const.inner hwcont
  -- Integrability of the three pieces of the expansion.
  have hP2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hPcont.pow 2)
  have hQ2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hQcont.pow 2)
  have hPQ : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      2 * (⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
        * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (continuous_const.mul (hPcont.mul hQcont))
  -- `b · A ξ = ⟨ξ, A† b⟩`: the degree-one part is the adjoint pairing.
  have hinner : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
        = ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))),
            ContinuousLinearMap.adjoint (firstHarmonic u) b⟫ := by
    intro ξ
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  -- Pointwise: `(b · (u - ū))² = (b · A ξ)² + 2 (b · A ξ)(b · w ξ) + (b · w ξ)²`.
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪b, u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u⟫ ^ 2
        = ⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2
          + 2 * (⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
            * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
          + ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2 := by
    intro ξ
    have hsplit : u (ξ : EuclideanSpace ℝ (Fin (d + 1))) - sphereAverage u
        = firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))
          + linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1))) := by
      simp only [linkResidual]; abel
    rw [hsplit, inner_add_right]; ring
  -- Integrability of `(b · A ξ)² + 2 (b · A ξ)(b · w ξ)`, for the first additive split.
  have hP2PQ : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2
        + 2 * (⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
          * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _
      ((hPcont.pow 2).add (continuous_const.mul (hPcont.mul hQcont)))
  -- The cross term vanishes: `b · w ξ` has no degree-one moment.
  have hcrosspt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
          * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
        = ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))),
              ContinuousLinearMap.adjoint (firstHarmonic u) b⟫
          • ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ := by
    intro ξ
    rw [hinner ξ, smul_eq_mul]
  have hcross : ∫ ξ, ⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
        * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hcrosspt)]
    exact (inner_linkResidual_moments hu b).2 (ContinuousLinearMap.adjoint (firstHarmonic u) b)
  -- The square of the first harmonic integrates to `‖A† b‖² / (d + 1)`.
  have hsq := integral_inner_CLM_sq (firstHarmonic u) b
  -- The three additive splits, stated with clean (definitionally matching) integrands.
  have split1 : ∫ ξ, (⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2
          + 2 * (⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
            * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
          + ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        = (∫ ξ, (⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2
            + 2 * (⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
              * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
          + ∫ ξ, ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_add hP2PQ hQ2
  have split2 : ∫ ξ, (⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2
          + 2 * (⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
            * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        = (∫ ξ, ⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
          + ∫ ξ, 2 * (⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
              * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_add hP2 hPQ
  have split3 : ∫ ξ, 2 * (⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
          * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        = 2 * ∫ ξ, ⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
            * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_const_mul 2 _
  -- Expand the square pointwise, then integrate term by term.
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt), split1, split2, split3, hcross,
    mul_zero, add_zero, hsq]

/-- **The height energy** `T_i` of `eq:diagfive` (`main.tex` lines 511–513):
`∫ |∇u|² (b · u)² = d |Aᵗ b|² / (d + 1) + 2 (d + 1) ∫ (b · w)² + excess`. -/
theorem integral_gradNormSq_mul_inner_sq (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, gradNormSq (homExt u) ξ * ⟪b, u ξ⟫ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (d : ℝ) / (d + 1) * ‖ContinuousLinearMap.adjoint (firstHarmonic u) b‖ ^ 2
        + 2 * ((d : ℝ) + 1) * residualMass u b + residualExcess u b := by
  have hs : ContDiffOn ℝ ∞ (homExt fun ζ => ⟪b, u ζ⟫)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := contDiffOn_const.inner ℝ hu.contDiffOn
  have h := energy_split_firstHarmonic d (fun ζ => ⟪b, u ζ⟫) hs
  simp only [sphereAverage_inner hu.contDiffOn, firstHarmonic_inner hu.contDiffOn,
    Real.norm_eq_abs, sq_abs, integral_inner_CLM_sq] at h
  have hres : (fun η : EuclideanSpace ℝ (Fin (d + 1)) =>
      ⟪b, u η⟫ - ⟪b, sphereAverage u⟫ - ⟪b, firstHarmonic u η⟫)
      = fun η => ⟪b, linkResidual u η⟫ := by
    funext η
    rw [linkResidual, inner_sub_right, inner_sub_right]
  rw [hres] at h
  rw [← rellich_inner_link u hu hharm b, h, residualExcess, finrank_euclideanSpace_fin]
  push_cast
  ring

/-- `⟪x, y⟫² ≤ ‖x‖² ‖y‖²` (Cauchy–Schwarz, squared). -/
private theorem inner_sq_le_normSq_mul {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] (x y : F) : ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  have h2 : |⟪x, y⟫| ^ 2 ≤ (‖x‖ * ‖y‖) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm x y) 2
  rwa [sq_abs, mul_pow] at h2

/-- **The mass in the hyperplane `⊥ m`** (`main.tex` lines 743–746): the degree-one part of the
projection of the link to `m^⊥` has at most the mass of the projection,
`|m|² ∫ |A ξ|² - |Aᵗ m|² / (d + 1) ≤ |m|² - ∫ ⟨m, u⟩²`. -/
theorem perp_mass_ge (hu : IsSmoothLink d k u) (m : EuclideanSpace ℝ (Fin (k + 1))) :
    ‖m‖ ^ 2 * (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - ‖ContinuousLinearMap.adjoint (firstHarmonic u) m‖ ^ 2 / ((d : ℝ) + 1)
      ≤ ‖m‖ ^ 2 - ∫ ξ, ⟪m, u ξ⟫ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- Pythagoras `∫ ‖u‖² − ‖ū‖² = ∫ ‖Aξ‖² + ∫ ‖w‖²`, together with `∫ ‖u‖² = 1`.
  have hpy := sphere_pythagoras d u hu.contDiffOn
  rw [sphere_integral_normSq_one d k u hu,
    show (∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        = ∫ ξ, ‖linkResidual u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) from rfl] at hpy
  -- The projection identity `∫ ⟪m, u − ū⟫² = ‖Aᵀ m‖² / (d + 1) + ρ(m)`.
  have hcomp := integral_inner_sub_average_sq hu.contDiffOn m
  -- Continuity of `u`, `⟪m, u·⟫`, `⟪m, u· − ū⟫` and `w` on the sphere.
  have hu_cont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u (ξ : _)) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hg1 : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ⟪m, u (ξ : _)⟫) :=
    continuous_const.inner hu_cont
  have hg2 : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪m, u (ξ : _) - sphereAverage u⟫) :=
    continuous_const.inner (hu_cont.sub continuous_const)
  have hwcont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => linkResidual u (ξ : _)) := by
    simp only [linkResidual]
    exact (hu_cont.sub continuous_const).sub
      ((firstHarmonic u).continuous.comp continuous_subtype_val)
  -- `∫ ⟪m, u⟫ = ⟪m, ū⟫`, hence `∫ ⟪m, u − ū⟫ = 0`.
  have hmu : (∫ ξ, ⟪m, u (ξ : _)⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = ⟪m, sphereAverage u⟫ :=
    sphereAverage_inner hu.contDiffOn m
  have hmean : (∫ ξ, ⟪m, u (ξ : _) - sphereAverage u⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 := by
    have e : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ⟪m, u (ξ : _) - sphereAverage u⟫ = ⟪m, u (ξ : _)⟫ - ⟪m, sphereAverage u⟫ :=
      fun ξ => inner_sub_right m (u ξ) (sphereAverage u)
    rw [integral_congr_ae (Filter.Eventually.of_forall e),
      integral_sub (integrable_sphere_of_continuous d _ hg1)
        (integrable_const (⟪m, sphereAverage u⟫ : ℝ)),
      hmu, integral_const, probReal_univ, one_smul, sub_self]
  -- Variance split `∫ ⟪m, u⟫² = ∫ ⟪m, u − ū⟫² + ⟪m, ū⟫²`.
  have hdecomp : (∫ ξ, ⟪m, u (ξ : _)⟫ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (∫ ξ, ⟪m, u (ξ : _) - sphereAverage u⟫ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ⟪m, sphereAverage u⟫ ^ 2 := by
    have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ⟪m, u (ξ : _)⟫ ^ 2 = ⟪m, u (ξ : _) - sphereAverage u⟫ ^ 2
            + 2 * ⟪m, sphereAverage u⟫ * ⟪m, u (ξ : _) - sphereAverage u⟫
            + ⟪m, sphereAverage u⟫ ^ 2 := by
      intro ξ
      have hc : ⟪m, u (ξ : _)⟫
          = ⟪m, u (ξ : _) - sphereAverage u⟫ + ⟪m, sphereAverage u⟫ := by
        rw [inner_sub_right]; ring
      rw [hc]; ring
    have intA : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪m, u (ξ : _) - sphereAverage u⟫ ^ 2)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (hg2.pow 2)
    have intB : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          2 * ⟪m, sphereAverage u⟫ * ⟪m, u (ξ : _) - sphereAverage u⟫)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (continuous_const.mul hg2)
    have intAB : Integrable
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪m, u (ξ : _) - sphereAverage u⟫ ^ 2
            + 2 * ⟪m, sphereAverage u⟫ * ⟪m, u (ξ : _) - sphereAverage u⟫)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ ((hg2.pow 2).add (continuous_const.mul hg2))
    have intC : Integrable
        (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ⟪m, sphereAverage u⟫ ^ 2)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := integrable_const _
    have split1 : (∫ ξ, (⟪m, u (ξ : _) - sphereAverage u⟫ ^ 2
            + 2 * ⟪m, sphereAverage u⟫ * ⟪m, u (ξ : _) - sphereAverage u⟫
            + ⟪m, sphereAverage u⟫ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        = (∫ ξ, (⟪m, u (ξ : _) - sphereAverage u⟫ ^ 2
              + 2 * ⟪m, sphereAverage u⟫ * ⟪m, u (ξ : _) - sphereAverage u⟫)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
          + ∫ ξ, ⟪m, sphereAverage u⟫ ^ 2
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integral_add intAB intC
    have split2 : (∫ ξ, (⟪m, u (ξ : _) - sphereAverage u⟫ ^ 2
            + 2 * ⟪m, sphereAverage u⟫ * ⟪m, u (ξ : _) - sphereAverage u⟫)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        = (∫ ξ, ⟪m, u (ξ : _) - sphereAverage u⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
          + ∫ ξ, 2 * ⟪m, sphereAverage u⟫ * ⟪m, u (ξ : _) - sphereAverage u⟫
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integral_add intA intB
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt), split1, split2,
      integral_const_mul, hmean, mul_zero, add_zero, integral_const, probReal_univ, one_smul]
  -- Cauchy–Schwarz on `ū` and pointwise on `w`.
  have hCSu : ⟪m, sphereAverage u⟫ ^ 2 ≤ ‖m‖ ^ 2 * ‖sphereAverage u‖ ^ 2 :=
    inner_sq_le_normSq_mul m (sphereAverage u)
  have hCSw : residualMass u m
      ≤ ‖m‖ ^ 2 * ∫ ξ, ‖linkResidual u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    simp only [residualMass]
    rw [← integral_const_mul]
    refine integral_mono ?_ ?_
      (fun ξ => inner_sq_le_normSq_mul m (linkResidual u (ξ : _)))
    · exact integrable_sphere_of_continuous d _ ((continuous_const.inner hwcont).pow 2)
    · exact integrable_sphere_of_continuous d _ (continuous_const.mul (hwcont.norm.pow 2))
  -- Multiply Pythagoras by `‖m‖²` and combine linearly.
  have hMS : ‖m‖ ^ 2 * (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ‖m‖ ^ 2 - ‖m‖ ^ 2 * ‖sphereAverage u‖ ^ 2
        - ‖m‖ ^ 2 * ∫ ξ, ‖linkResidual u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    linear_combination -‖m‖ ^ 2 * hpy
  linarith [hcomp, hdecomp, hCSu, hCSw, hMS]

end HarmonicMap
