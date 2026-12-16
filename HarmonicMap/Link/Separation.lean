module

public import HarmonicMap.Defs.RadialTest
public import HarmonicMap.Defs.TangentMap
public import HarmonicMap.Defs.Link
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Calculus.GradInner
public import HarmonicMap.Calculus.Continuity
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.Support
public import HarmonicMap.Port.Polar
public import HarmonicMap.Sphere.Polar
public import HarmonicMap.Sphere.Measure

/-!
# Separation of variables for the second variation

For the separated test field `Ψ(rξ) = η(r) W(ξ)` the second variation of a smooth degree-0
homogeneous map splits into a radial and an angular factor (`main.tex` `pr:link`, lines 263–266):
`Q_U(Ψ) = M ((∫ r^d η'²) ∫ |W|² + (∫ r^{d-2} η²) Q(W))`, with `M` the total mass of
`volume.toSphere` and the angular integrals taken for the normalized measure.
-/

open MeasureTheory Metric
open scoped ContDiff

@[expose] public section

namespace HarmonicMap

/-- Pointwise squared gradient norm `|∇Ψ|²` of the separated field: the cross term vanishes
(`main.tex` lines 264–269). -/
theorem gradNormSq_sepTestField_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (η : ℝ → ℝ) {W : E → F} (hη : ContDiff ℝ ∞ η)
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set E)) {x : E} (hx : x ≠ 0) :
    gradNormSq (sepTestField η W) x =
      deriv η ‖x‖ ^ 2 * ‖homExt W x‖ ^ 2 + η ‖x‖ ^ 2 * gradNormSq (homExt W) x := by
  -- Differentiability of the radial factor `y ↦ η ‖y‖` and of the angular factor `homExt W` at `x`.
  have hηd : DifferentiableAt ℝ η ‖x‖ := (hη.differentiable (by simp)).differentiableAt
  have hnorm : DifferentiableAt ℝ (fun y : E => ‖y‖) x :=
    DifferentiableAt.norm (𝕜 := ℝ) differentiableAt_id hx
  have hφ : DifferentiableAt ℝ (fun y => η ‖y‖) x := hηd.comp x hnorm
  have hG : DifferentiableAt ℝ (homExt W) x :=
    (hW.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  -- Radial gradient `∇(η ∘ ‖·‖)(x) = η'(‖x‖) ‖x‖⁻¹ x`, and its norm `|η'(‖x‖)|`.
  have hgrad : gradient (fun y => η ‖y‖) x = deriv η ‖x‖ • (‖x‖⁻¹ • x) :=
    gradient_comp_norm η hx hηd
  have hunit : ‖(‖x‖⁻¹ : ℝ) • x‖ = 1 := norm_smul_inv_norm hx
  have hgradnorm : ‖gradient (fun y => η ‖y‖) x‖ ^ 2 = deriv η ‖x‖ ^ 2 := by
    rw [hgrad, norm_smul, hunit, mul_one, Real.norm_eq_abs, sq_abs]
  -- The cross term is a multiple of the vanishing radial derivative `D(homExt W)(x) x = 0`.
  have hcross : fderiv ℝ (homExt W) x (gradient (fun y => η ‖y‖) x) = 0 := by
    rw [hgrad]
    simp only [map_smul]
    rw [fderiv_homExt_apply_self_eq_zero hW hx, smul_zero, smul_zero]
  -- Leibniz expansion of `|∇(φ G)|²` (child `gradNormSq_smul_apply`); `sepTestField η W = φ • G`.
  have key : gradNormSq (sepTestField η W) x =
      ‖gradient (fun y => η ‖y‖) x‖ ^ 2 * ‖homExt W x‖ ^ 2
        + 2 * η ‖x‖ * inner ℝ (homExt W x)
            (fderiv ℝ (homExt W) x (gradient (fun y => η ‖y‖) x))
        + η ‖x‖ ^ 2 * gradNormSq (homExt W) x :=
    gradNormSq_smul_apply (fun y => η ‖y‖) (homExt W) hφ hG
  rw [key, hgradnorm, hcross, inner_zero_right]
  ring

/-- Integrability of the radial-energy term `η'(‖x‖)² ‖homExt W x‖²`. -/
theorem integrable_sepTestField_radialTerm {d k : ℕ}
    {W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη0 : ∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) :
    Integrable (fun x => deriv η ‖x‖ ^ 2 * ‖homExt W x‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  obtain ⟨ε, hε, hηeq⟩ := hη0
  -- `η'` is continuous and compactly supported.
  have hderivcont : Continuous (deriv η) := hη.continuous_deriv (by simp)
  have hderivcs : HasCompactSupport (deriv η) := HasCompactSupport.deriv hηc
  -- `η'` vanishes below `ε`, because `η` is locally `0` there.
  have hderivzero : ∀ t : ℝ, t < ε → deriv η t = 0 := by
    intro t ht
    have hmem : Set.Iio ε ∈ nhds t := isOpen_Iio.mem_nhds ht
    have heq : η =ᶠ[nhds t] (0 : ℝ → ℝ) := by
      filter_upwards [hmem] with s hs using hηeq hs
    rw [heq.deriv_eq]; simp
  -- The integrand is continuous: a product of continuous factors away from `0`, and
  -- identically `0` on the ball of radius `ε` around `0`.
  have hFcont : Continuous
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) => deriv η ‖x‖ ^ 2 * ‖homExt W x‖ ^ 2) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have heventually :
          (fun y : EuclideanSpace ℝ (Fin (d + 1)) => deriv η ‖y‖ ^ 2 * ‖homExt W y‖ ^ 2)
            =ᶠ[nhds (0 : EuclideanSpace ℝ (Fin (d + 1)))] (fun _ => 0) := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (d + 1))) hε] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        rw [hderivzero ‖y‖ hy]; ring
      exact continuousAt_const.congr heventually.symm
    · have hopen : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) ∈ nhds x :=
        isOpen_compl_singleton.mem_nhds hx
      have hg : ContinuousAt
          (fun y : EuclideanSpace ℝ (Fin (d + 1)) => deriv η ‖y‖ ^ 2) x :=
        ((hderivcont.comp continuous_norm).continuousAt).pow 2
      have hhon : ContinuousOn
          (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖homExt W y‖ ^ 2)
          ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
        (hW.continuousOn.norm).pow 2
      exact hg.mul (hhon.continuousAt hopen)
  -- The integrand has compact support: `η' ∘ ‖·‖` vanishes outside a closed ball.
  have hFcs : HasCompactSupport
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) => deriv η ‖x‖ ^ 2 * ‖homExt W x‖ ^ 2) := by
    obtain ⟨R, hR⟩ := hderivcs.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine HasCompactSupport.intro
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R) (fun x hx => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hz : deriv η ‖x‖ = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hmem' := hR hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg x)] at hmem'
      linarith
    rw [hz]; ring
  exact hFcont.integrable_of_hasCompactSupport hFcs

/-- Integrability of the angular (Jacobi) term
`η(‖x‖)² (|∇ homExt W|² - |∇ homExt U|² ‖homExt W‖²)`. -/
theorem integrable_sepTestField_angularTerm {d k : ℕ}
    {U W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hU : ContDiffOn ℝ ∞ (homExt U) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (hW : ContDiffOn ℝ ∞ (homExt W) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    {η : ℝ → ℝ} (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη0 : ∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) :
    Integrable (fun x => η ‖x‖ ^ 2 *
        (gradNormSq (homExt W) x - gradNormSq (homExt U) x * ‖homExt W x‖ ^ 2))
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  obtain ⟨ε, hε, hηeq⟩ := hη0
  -- `η` vanishes below `ε`, because it is locally `0` there.
  have hηzero : ∀ t : ℝ, t < ε → η t = 0 := fun t ht => by
    simpa using hηeq (Set.mem_Iio.mpr ht)
  -- Continuity off the origin of the angular density: the two Dirichlet densities are
  -- continuous where the extensions are smooth (`continuousOn_gradInner` + `gradInner_self`).
  have hA : ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin (d + 1)) => η ‖y‖ ^ 2)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    ((hη.continuous.comp continuous_norm).continuousOn).pow 2
  have hB : ContinuousOn (gradNormSq (homExt W))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have h := continuousOn_gradInner hW hW isOpen_compl_singleton
    rwa [funext (fun y => gradInner_self (homExt W) y)] at h
  have hC : ContinuousOn (gradNormSq (homExt U))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have h := continuousOn_gradInner hU hU isOpen_compl_singleton
    rwa [funext (fun y => gradInner_self (homExt U) y)] at h
  have hD : ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖homExt W y‖ ^ 2)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (hW.continuousOn.norm).pow 2
  have hcProd : ContinuousOn
      (fun y : EuclideanSpace ℝ (Fin (d + 1)) => η ‖y‖ ^ 2 *
        (gradNormSq (homExt W) y - gradNormSq (homExt U) y * ‖homExt W y‖ ^ 2))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    hA.mul (hB.sub (hC.mul hD))
  -- The integrand is continuous everywhere: continuous off `0`, and identically `0` near `0`.
  have hFcont : Continuous
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) => η ‖x‖ ^ 2 *
        (gradNormSq (homExt W) x - gradNormSq (homExt U) x * ‖homExt W x‖ ^ 2)) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      have heventually :
          (fun y : EuclideanSpace ℝ (Fin (d + 1)) => η ‖y‖ ^ 2 *
              (gradNormSq (homExt W) y - gradNormSq (homExt U) y * ‖homExt W y‖ ^ 2))
            =ᶠ[nhds (0 : EuclideanSpace ℝ (Fin (d + 1)))] (fun _ => 0) := by
        filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin (d + 1))) hε] with y hy
        rw [Metric.mem_ball, dist_zero_right] at hy
        rw [hηzero ‖y‖ hy]; ring
      exact continuousAt_const.congr heventually.symm
    · exact hcProd.continuousAt (isOpen_compl_singleton.mem_nhds hx)
  -- The integrand has compact support: the factor `η ∘ ‖·‖` vanishes outside a closed ball.
  have hFcs : HasCompactSupport
      (fun x : EuclideanSpace ℝ (Fin (d + 1)) => η ‖x‖ ^ 2 *
        (gradNormSq (homExt W) x - gradNormSq (homExt U) x * ‖homExt W x‖ ^ 2)) := by
    obtain ⟨R, hR⟩ := hηc.isCompact.isBounded.subset_closedBall (0 : ℝ)
    refine HasCompactSupport.intro
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (d + 1))) R) (fun x hx => ?_)
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    have hz : η ‖x‖ = 0 := by
      apply image_eq_zero_of_notMem_tsupport
      intro hmem
      have hmem' := hR hmem
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg x)] at hmem'
      linarith
    rw [hz]; ring
  exact hFcont.integrable_of_hasCompactSupport hFcs

/-- Separation of variables for `Q_U` on the separated test field. -/
theorem secondVariation_sepTestField_eq {d k : ℕ}
    {U W : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}
    (hU : IsSmoothTangentMap (d + 1) k U) (hW : IsLinkVariation U W) {η : ℝ → ℝ}
    (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hη0 : ∃ ε > 0, Set.EqOn η 0 (Set.Iio ε)) :
    secondVariation U (sepTestField η W) =
      ((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere.real Set.univ) *
        ((∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv η r ^ 2) *
            (∫ ξ, ‖W ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) +
          (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2) * shiftedJacobiForm 0 U W) := by
  -- Children-supplied smoothness facts.
  obtain ⟨hWdiff, _hWperp⟩ := hW
  have hUdiff : ContDiffOn ℝ ∞ (homExt U)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    hU.contDiffOn.congr fun x hx => homExt_eqOn_of_homogeneous hU.homogeneous hx
  -- Integrability of the two separated pieces (children).
  have hint1 : Integrable (fun x => deriv η ‖x‖ ^ 2 * ‖homExt W x‖ ^ 2)
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sepTestField_radialTerm hWdiff hη hηc hη0
  have hint2 : Integrable (fun x => η ‖x‖ ^ 2 *
        (gradNormSq (homExt W) x - gradNormSq (homExt U) x * ‖homExt W x‖ ^ 2))
      (volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sepTestField_angularTerm hUdiff hWdiff hη hηc hη0
  -- Pointwise splitting of the integrand off the origin (measure-zero at `0`).
  have hsplit : secondVariation U (sepTestField η W)
      = (∫ x, deriv η ‖x‖ ^ 2 * ‖homExt W x‖ ^ 2
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))))
        + (∫ x, η ‖x‖ ^ 2 *
            (gradNormSq (homExt W) x - gradNormSq (homExt U) x * ‖homExt W x‖ ^ 2)
            ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1))))) := by
    rw [← integral_add hint1 hint2]
    unfold secondVariation
    refine integral_congr_ae ?_
    have hz : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))),
        x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
      rw [ae_iff]; simp
    filter_upwards [hz] with x hx
    have hx' : x ≠ 0 := hx
    rw [gradNormSq_sepTestField_apply η hη hWdiff hx',
      gradNormSq_eqOn_homExt_of_homogeneous hU.homogeneous hx']
    simp only [sepTestField, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  -- Radial × angular split of the radial-energy term.
  have hT1 : (∫ x, deriv η ‖x‖ ^ 2 * ‖homExt W x‖ ^ 2
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (∫ r in Set.Ioi (0 : ℝ), r ^ d * deriv η r ^ 2)
        * (((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere.real Set.univ)
          * ∫ ξ, ‖W ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
    have hsep : ∀ r : ℝ, 0 < r → ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        deriv η ‖r • u‖ ^ 2 * ‖homExt W (r • u)‖ ^ 2
          = deriv η r ^ 2 * ‖homExt W u‖ ^ 2 := by
      intro r hr u hu
      have hnorm : ‖r • u‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, mem_sphere_zero_iff_norm.mp hu, mul_one]
      rw [hnorm, homExt_smul_eq W hr u]
    have hra := integral_radialAngular_toSphere
      (ρ := fun r => deriv η r ^ 2) (a := fun x => ‖homExt W x‖ ^ 2)
      (f := fun x => deriv η ‖x‖ ^ 2 * ‖homExt W x‖ ^ 2) hint1 hsep
    simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at hra
    rw [hra]
    have hpt : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ‖homExt W (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2)
        = fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          ‖W (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2 := by
      funext ξ
      have hξ : ‖(ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
      simp only [homExt, hξ, inv_one, one_smul]
    rw [hpt, integral_toSphere_eq_real_smul_sphereMeasure
      (E := EuclideanSpace ℝ (Fin (d + 1)))
      (fun ξ => ‖W (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2)]
  -- Radial × angular split of the Jacobi term.
  have hT2 : (∫ x, η ‖x‖ ^ 2 *
          (gradNormSq (homExt W) x - gradNormSq (homExt U) x * ‖homExt W x‖ ^ 2)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2)
        * (((volume : Measure (EuclideanSpace ℝ (Fin (d + 1)))).toSphere.real Set.univ)
          * shiftedJacobiForm 0 U W) := by
    have hsep : ∀ r : ℝ, 0 < r → ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        η ‖r • u‖ ^ 2 *
            (gradNormSq (homExt W) (r • u)
              - gradNormSq (homExt U) (r • u) * ‖homExt W (r • u)‖ ^ 2)
          = ((r ^ 2)⁻¹ * η r ^ 2) *
            (gradNormSq (homExt W) u - gradNormSq (homExt U) u * ‖homExt W u‖ ^ 2) := by
      intro r hr u hu
      have hu1 : ‖u‖ = 1 := mem_sphere_zero_iff_norm.mp hu
      have hu0 : u ≠ 0 := by
        intro h; rw [h, norm_zero] at hu1; norm_num at hu1
      have hnorm : ‖r • u‖ = r := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr, hu1, mul_one]
      rw [hnorm, gradNormSq_homExt_smul hWdiff hr hu0,
        gradNormSq_homExt_smul hUdiff hr hu0, homExt_smul_eq W hr u]
      ring
    have hra := integral_radialAngular_toSphere
      (ρ := fun r => (r ^ 2)⁻¹ * η r ^ 2)
      (a := fun x => gradNormSq (homExt W) x - gradNormSq (homExt U) x * ‖homExt W x‖ ^ 2)
      (f := fun x => η ‖x‖ ^ 2 *
        (gradNormSq (homExt W) x - gradNormSq (homExt U) x * ‖homExt W x‖ ^ 2)) hint2 hsep
    simp only [finrank_euclideanSpace_fin, Nat.add_sub_cancel] at hra
    rw [hra, show (∫ r in Set.Ioi (0 : ℝ), r ^ d * ((r ^ 2)⁻¹ * η r ^ 2))
          = ∫ r in Set.Ioi (0 : ℝ), r ^ d * (r ^ 2)⁻¹ * η r ^ 2 from
        integral_congr_ae (ae_of_all _ fun r => by ring),
      integral_toSphere_eq_real_smul_sphereMeasure
        (E := EuclideanSpace ℝ (Fin (d + 1)))
        (fun ξ => gradNormSq (homExt W) (ξ : EuclideanSpace ℝ (Fin (d + 1)))
          - gradNormSq (homExt U) (ξ : EuclideanSpace ℝ (Fin (d + 1)))
            * ‖homExt W (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ ^ 2)]
    congr 1
    unfold shiftedJacobiForm
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ξ => ?_)
    have hWξ : homExt W (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        = W (ξ : EuclideanSpace ℝ (Fin (d + 1))) := by
      have hξ : ‖(ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
      simp only [homExt, hξ, inv_one, one_smul]
    simp only [hWξ]; ring
  rw [hsplit, hT1, hT2]; ring

end HarmonicMap
