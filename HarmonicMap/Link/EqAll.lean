module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.RoundHarmonics
public import HarmonicMap.Defs.LinkTestField
public import HarmonicMap.Link.JacobiForm
public import HarmonicMap.Sphere.Measure
public import HarmonicMap.Calculus.HomExt
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The stability upper bound from `eq:all`

`main.tex` `lem:pairs` (lines 361–402) and `pr:low` (line 409). For a smooth harmonic link
`u : S^d → S^k` and an orthonormal target basis `(b_α)`, the fields `W_{b_α} = P b_α - K_{b_α} u`
satisfy `eq:all`: `∑_α H_h(W_{b_α}) = k h c - (k - 2) E - h (k - 1) (B - ∫ ⟪ū, u⟫²)` with
`c = 1 - ‖ū‖²`, `B = ‖ū‖²` (the paper's `B (1 - ν) = B - ∫ (ū·u)²`); the identity holds for every
shift `h`. For `d = k = 3` (`h = 1`), stability gives `E ≤ 3 c`.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace ContDiff Laplacian

@[expose] public section

namespace HarmonicMap

/-- The paired fields `W_b` are admissible link variations. -/
theorem linkTestField_isLinkVariation {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (b : EuclideanSpace ℝ (Fin (k + 1))) :
    IsLinkVariation u (linkTestField u b) := by
  constructor
  · -- Smoothness of `homExt W_b` off the origin.
    -- `homExt` distributes over the pointwise algebra: each `u ζ` becomes `homExt u x`.
    have hrw : homExt (linkTestField u b) = fun x =>
        (b - ⟪homExt u x, b⟫ • homExt u x)
          - (⟪sphereAverage u, homExt u x⟫ • b - ⟪b, homExt u x⟫ • sphereAverage u) := by
      funext x
      simp only [homExt, linkTestField]
    rw [hrw]
    have hg : ContDiffOn ℝ ∞ (homExt u)
        ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := hu.contDiffOn
    have hcb : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin (d + 1)) => b) {0}ᶜ :=
      contDiffOn_const
    have hcbar : ContDiffOn ℝ ∞
        (fun _ : EuclideanSpace ℝ (Fin (d + 1)) => sphereAverage u) {0}ᶜ := contDiffOn_const
    -- Each inner-product density is a constant continuous linear map precomposed with `homExt u`.
    have h1 : ContDiffOn ℝ ∞ (fun x => (⟪homExt u x, b⟫ : ℝ)) {0}ᶜ := by
      have he : (fun x => (⟪homExt u x, b⟫ : ℝ))
          = fun x => (innerSL ℝ b) (homExt u x) := by
        funext x; rw [innerSL_apply_apply]; exact real_inner_comm b (homExt u x)
      rw [he]; exact (innerSL ℝ b).contDiff.comp_contDiffOn hg
    have h2 : ContDiffOn ℝ ∞ (fun x => (⟪sphereAverage u, homExt u x⟫ : ℝ)) {0}ᶜ := by
      have he : (fun x => (⟪sphereAverage u, homExt u x⟫ : ℝ))
          = fun x => (innerSL ℝ (sphereAverage u)) (homExt u x) := by
        funext x; rw [innerSL_apply_apply]
      rw [he]; exact (innerSL ℝ (sphereAverage u)).contDiff.comp_contDiffOn hg
    have h3 : ContDiffOn ℝ ∞ (fun x => (⟪b, homExt u x⟫ : ℝ)) {0}ᶜ := by
      have he : (fun x => (⟪b, homExt u x⟫ : ℝ))
          = fun x => (innerSL ℝ b) (homExt u x) := by
        funext x; rw [innerSL_apply_apply]
      rw [he]; exact (innerSL ℝ b).contDiff.comp_contDiffOn hg
    exact (hcb.sub (h1.smul hg)).sub ((h2.smul hcb).sub (h3.smul hcbar))
  · -- Orthogonality `⟪u ξ, W_b ξ⟫ = 0` on the sphere, using `‖u ξ‖ = 1`.
    intro ξ hξ
    have hy : ⟪u ξ, u ξ⟫ = (1 : ℝ) := by
      have hn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
      rw [real_inner_self_eq_norm_mul_norm, hn, mul_one]
    simp only [linkTestField, inner_sub_right, real_inner_smul_right]
    rw [hy, real_inner_comm (sphereAverage u) (u ξ), real_inner_comm b (u ξ)]
    ring

/-- Rellich identity for `y = ⟪b, u⟫`: `∫ |∇y|² = ∫ |∇u|² y²` for a smooth harmonic link. -/
theorem rellich_inner_link {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, gradNormSq (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ξ
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, gradNormSq (homExt u) ξ * ⟪b, u ξ⟫ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- `y = ⟪b, u ·⟫` is `u` composed with the constant continuous linear map `K = innerSL b`.
  set K : EuclideanSpace ℝ (Fin (k + 1)) →L[ℝ] ℝ := innerSL ℝ b with hK
  have hyK : (fun ζ => (⟪b, u ζ⟫ : ℝ)) = fun ζ => K (u ζ) := by
    funext ζ; rw [hK, innerSL_apply_apply]
  -- Smoothness of `homExt y` off the origin: `homExt y = K ∘ homExt u`.
  have hsmooth : ContDiffOn ℝ ∞ (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
    have h1 : homExt (fun ζ => (⟪b, u ζ⟫ : ℝ)) = fun x => K (homExt u x) := by
      funext x; simp only [homExt, hK, innerSL_apply_apply]
    rw [h1]
    exact K.contDiff.comp_contDiffOn hu.contDiffOn
  -- `∫ |∇y|² = ∫ ⟨∇y, ∇y⟩` (diagonal of `gradInner`), then Green's identity with `f = g = y`.
  have hLHS : (∫ ξ, gradNormSq (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∫ ξ, gradInner (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ)))
            (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_congr_ae (Filter.Eventually.of_forall (fun ξ => (gradInner_self _ _).symm))
  rw [hLHS, sphere_green_identity d (fun ζ => (⟪b, u ζ⟫ : ℝ)) (fun ζ => (⟪b, u ζ⟫ : ℝ))
      hsmooth hsmooth, ← integral_neg]
  -- Pointwise on `S^d`: `Δ (homExt y) = -|∇u|² y` (harmonic-link Laplacian child, `K = innerSL b`).
  refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
  have hΔ : Δ (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ↑ξ
      = -(gradNormSq (homExt u) ↑ξ) * ⟪b, u ↑ξ⟫ := by
    have hlap := laplacian_homExt_CLM_comp_link u hu hharm K (↑ξ) ξ.2
    rw [← hyK] at hlap
    rw [hlap, hK, innerSL_apply_apply, smul_eq_mul]
  simp only [Real.inner_apply, hΔ]
  ring

/-- The tangential projection `Pb = b - ⟪u, b⟫ u` has a smooth degree-0 extension. -/
theorem contDiffOn_homExt_proj {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ContDiffOn ℝ ∞ (homExt (fun ζ => b - ⟪u ζ, b⟫ • u ζ))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- `homExt` distributes over the pointwise algebra: each `u ζ` becomes `homExt u x`.
  have hrw : homExt (fun ζ => b - ⟪u ζ, b⟫ • u ζ)
      = fun x => b - ⟪homExt u x, b⟫ • homExt u x := by
    funext x
    simp only [homExt]
  rw [hrw]
  have hg : ContDiffOn ℝ ∞ (homExt u)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := hu.contDiffOn
  have hcb : ContDiffOn ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin (d + 1)) => b) {0}ᶜ :=
    contDiffOn_const
  -- The inner-product density is a constant continuous linear map precomposed with `homExt u`.
  have h1 : ContDiffOn ℝ ∞ (fun x => (⟪homExt u x, b⟫ : ℝ)) {0}ᶜ := by
    have he : (fun x => (⟪homExt u x, b⟫ : ℝ))
        = fun x => (innerSL ℝ b) (homExt u x) := by
      funext x; rw [innerSL_apply_apply]; exact real_inner_comm b (homExt u x)
    rw [he]; exact (innerSL ℝ b).contDiff.comp_contDiffOn hg
  exact hcb.sub (h1.smul hg)

/-- On `S^d`, `|∇(Pb)|² = |∇⟪b, u⟫|² + ⟪b, u⟫² |∇u|²` (the cross term vanishes as `‖u‖ = 1`). -/
theorem gradNormSq_homExt_proj {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (b : EuclideanSpace ℝ (Fin (k + 1)))
    {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    gradNormSq (homExt (fun ζ => b - ⟪u ζ, b⟫ • u ζ)) ξ
      = gradNormSq (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ξ
        + ⟪b, u ξ⟫ ^ 2 * gradNormSq (homExt u) ξ := by
  -- Basic facts about `ξ` on the unit sphere.
  have hξnorm : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := fun h => by simp [h] at hξnorm
  have hξmem : ξ ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by simpa using hξ0
  -- `homExt u` is differentiable at `ξ` and unit-normed off the origin.
  have hUdiff : DifferentiableAt ℝ (homExt u) ξ :=
    (hu.contDiffOn.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds hξmem)
  have hUnorm : ∀ x : EuclideanSpace ℝ (Fin (d + 1)), x ≠ 0 → ‖homExt u x‖ = 1 := by
    intro x hx
    have hmem : (‖x‖⁻¹ : ℝ) • x ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
      rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (𝕜 := ℝ) hx
    have hu1 := hu.mapsTo_sphere _ hmem
    rw [mem_sphere_zero_iff_norm] at hu1
    simpa only [homExt] using hu1
  have hUξ : homExt u ξ = u ξ := by
    simp only [homExt, hξnorm, inv_one, one_smul]
  have hUnξ : ‖homExt u ξ‖ = 1 := hUnorm ξ hξ0
  -- Orthogonality of `homExt u` to its own derivative, from `‖homExt u‖ = 1` off the origin.
  have hortho : ∀ v : EuclideanSpace ℝ (Fin (d + 1)),
      (⟪homExt u ξ, fderiv ℝ (homExt u) ξ v⟫ : ℝ) = 0 := by
    intro v
    have hNconst : (fun x => (⟪homExt u x, homExt u x⟫ : ℝ)) =ᶠ[nhds ξ] fun _ => (1 : ℝ) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hξmem] with x hx
      have hx0 : x ≠ 0 := by simpa using hx
      rw [real_inner_self_eq_norm_sq, hUnorm x hx0]; norm_num
    have hfd0v : fderiv ℝ (fun x => (⟪homExt u x, homExt u x⟫ : ℝ)) ξ v = 0 := by
      rw [hNconst.fderiv_eq]; simp
    have h := fderiv_inner_apply (𝕜 := ℝ) (f := homExt u) (g := homExt u) hUdiff hUdiff v
    rw [hfd0v, real_inner_comm (homExt u ξ) (fderiv ℝ (homExt u) ξ v)] at h
    linarith
  -- A scalar-smul norm-square identity in the target space.
  have hns : ∀ (r : ℝ) (z : EuclideanSpace ℝ (Fin (k + 1))),
      ‖r • z‖ ^ 2 = r ^ 2 * ‖z‖ ^ 2 := by
    intro r z
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  -- Differentiability of the scalar density `y = ⟪b, homExt u ·⟫`.
  have hφdiff : DifferentiableAt ℝ (fun x => (⟪b, homExt u x⟫ : ℝ)) ξ :=
    DifferentiableAt.inner (𝕜 := ℝ) (differentiableAt_const b) hUdiff
  -- Distribute `homExt` over the pointwise algebra and rewrite the sphere value `u ξ`.
  have hP : homExt (fun ζ => b - ⟪u ζ, b⟫ • u ζ)
      = fun x => b - (⟪b, homExt u x⟫ : ℝ) • homExt u x := by
    funext x; simp only [homExt]; rw [real_inner_comm]
  have hY : homExt (fun ζ => (⟪b, u ζ⟫ : ℝ)) = fun x => (⟪b, homExt u x⟫ : ℝ) := by
    funext x; simp only [homExt]
  rw [hP, hY, ← hUξ]
  -- The Fréchet derivative of the projection field at `ξ` (Leibniz rule for `y • homExt u`).
  have hPhfd : HasFDerivAt (fun x => b - (⟪b, homExt u x⟫ : ℝ) • homExt u x)
      (-((⟪b, homExt u ξ⟫ : ℝ) • fderiv ℝ (homExt u) ξ
          + (fderiv ℝ (fun x => (⟪b, homExt u x⟫ : ℝ)) ξ).smulRight (homExt u ξ))) ξ :=
    HasFDerivAt.const_sub (HasFDerivAt.smul hφdiff.hasFDerivAt hUdiff.hasFDerivAt) b
  -- Expand all Dirichlet densities over `stdOrthonormalBasis` and compare termwise.
  simp only [gradNormSq]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  set e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (d + 1))) i with he
  have hPapp : fderiv ℝ (fun x => b - (⟪b, homExt u x⟫ : ℝ) • homExt u x) ξ e
      = -((⟪b, homExt u ξ⟫ : ℝ) • fderiv ℝ (homExt u) ξ e
          + fderiv ℝ (fun x => (⟪b, homExt u x⟫ : ℝ)) ξ e • homExt u ξ) := by
    rw [hPhfd.fderiv]; simp
  have hcross : (⟪fderiv ℝ (homExt u) ξ e, homExt u ξ⟫ : ℝ) = 0 := by
    rw [real_inner_comm]; exact hortho e
  rw [hPapp, norm_neg, norm_add_sq_real, hns, hns, real_inner_smul_left,
    real_inner_smul_right, hcross, hUnξ, Real.norm_eq_abs, sq_abs]
  ring

/-- For a unit `b`, `‖b - ⟪u, b⟫ u‖² = 1 - ⟪b, u⟫²` on `S^d`. -/
theorem normSq_proj_unit {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) {b : EuclideanSpace ℝ (Fin (k + 1))} (hb : ‖b‖ = 1)
    {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ‖b - ⟪u ξ, b⟫ • u ξ‖ ^ 2 = 1 - ⟪b, u ξ⟫ ^ 2 := by
  -- `u ξ` is a unit vector on `S^d`.
  have hv : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ)
  have hcomm : (⟪u ξ, b⟫ : ℝ) = ⟪b, u ξ⟫ := real_inner_comm b (u ξ)
  -- Expand `‖b - ⟪u ξ, b⟫ • u ξ‖²` and use `‖b‖ = ‖u ξ‖ = 1`.
  rw [norm_sub_sq_real, hb, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
    hv, hcomm]
  ring

/-- For a unit target vector `b` and a harmonic link, `Q(W_b) = 3 ∫ |∇u|² ⟪b, u⟫² - E`
(`main.tex` lines 380–385). -/
theorem shiftedJacobiForm_zero_linkTestField_unit {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    {b : EuclideanSpace ℝ (Fin (k + 1))} (hb : ‖b‖ = 1) :
    shiftedJacobiForm 0 u (linkTestField u b)
      = 3 * (∫ ξ, gradNormSq (homExt u) ξ * ⟪b, u ξ⟫ ^ 2
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - ∫ ξ, gradNormSq (homExt u) ξ
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- Every sphere point is nonzero, so it lies in the domain of the degree-0 extensions.
  have hmem : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  -- `W_b = V - K_b ∘ u` with `V = Pb` the tangential projection and `K_b` the constant linear
  -- map `x ↦ ⟪ū, x⟫ b - ⟪b, x⟫ ū`.  Jacobi invariance kills the `K_b ∘ u` part.
  have key : shiftedJacobiForm 0 u (linkTestField u b)
      = shiftedJacobiForm 0 u (fun ξ => b - ⟪u ξ, b⟫ • u ξ) := by
    have hfield : linkTestField u b
        = (fun ξ => (b - ⟪u ξ, b⟫ • u ξ)
            - ((innerSL ℝ (sphereAverage u)).smulRight b
               - (innerSL ℝ b).smulRight (sphereAverage u)) (u ξ)) := by
      funext ξ
      simp only [linkTestField, sub_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply]
    rw [hfield]
    exact shiftedJacobiForm_zero_sub_CLM_comp u hu hharm
      ((innerSL ℝ (sphereAverage u)).smulRight b - (innerSL ℝ b).smulRight (sphereAverage u))
      (fun ξ => b - ⟪u ξ, b⟫ • u ξ) (contDiffOn_homExt_proj u hu b)
  -- Continuity of the three gradient densities on the (compact) sphere subtype.
  have cG : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => gradNormSq (homExt u) ↑ξ) := by
    have h := continuousOn_gradInner hu.contDiffOn hu.contDiffOn isOpen_compl_singleton
    rw [funext (fun x => gradInner_self (homExt u) x)] at h
    exact h.comp_continuous continuous_subtype_val hmem
  have cP : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        gradNormSq (homExt (fun ζ => b - ⟪u ζ, b⟫ • u ζ)) ↑ξ) := by
    have hproj := contDiffOn_homExt_proj u hu b
    have h := continuousOn_gradInner hproj hproj isOpen_compl_singleton
    rw [funext (fun x => gradInner_self (homExt (fun ζ => b - ⟪u ζ, b⟫ • u ζ)) x)] at h
    exact h.comp_continuous continuous_subtype_val hmem
  have cy : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => (⟪b, u ↑ξ⟫ : ℝ)) :=
    continuous_const.inner (continuous_sphere_restrict hu.contDiffOn.continuousOn)
  -- `|∇⟪b,u⟫|²` is continuous via the projection identity `|∇Pb|² = |∇⟪b,u⟫|² + ⟪b,u⟫²|∇u|²`.
  have cGy : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        gradNormSq (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ↑ξ) := by
    have heq : (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          gradNormSq (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ↑ξ)
        = (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
          gradNormSq (homExt (fun ζ => b - ⟪u ζ, b⟫ • u ζ)) ↑ξ
            - ⟪b, u ↑ξ⟫ ^ 2 * gradNormSq (homExt u) ↑ξ) := by
      funext ξ
      rw [gradNormSq_homExt_proj u hu b ξ.2]; ring
    rw [heq]
    exact cP.sub ((cy.pow 2).mul cG)
  have iGy := integrable_sphere_of_continuous d _ cGy
  have iGy2 : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        2 * (gradNormSq (homExt u) ↑ξ * ⟪b, u ↑ξ⟫ ^ 2))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (continuous_const.mul (cG.mul (cy.pow 2)))
  have iG := integrable_sphere_of_continuous d _ cG
  -- Unfold `Q(Pb)` and substitute the pointwise children `gradNormSq_homExt_proj`,
  -- `normSq_proj_unit`: the integrand becomes `|∇⟪b,u⟫|² + 2|∇u|²⟪b,u⟫² - |∇u|²`.
  have hunfold : shiftedJacobiForm 0 u (fun ξ => b - ⟪u ξ, b⟫ • u ξ)
      = ∫ ξ, (gradNormSq (homExt (fun ζ => b - ⟪u ζ, b⟫ • u ζ)) ↑ξ
              + (0 - gradNormSq (homExt u) ↑ξ) * ‖b - ⟪u ↑ξ, b⟫ • u ↑ξ‖ ^ 2)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := rfl
  have hJ : shiftedJacobiForm 0 u (fun ξ => b - ⟪u ξ, b⟫ • u ξ)
      = ∫ ξ, (gradNormSq (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ↑ξ
              + 2 * (gradNormSq (homExt u) ↑ξ * ⟪b, u ↑ξ⟫ ^ 2)
              - gradNormSq (homExt u) ↑ξ)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [hunfold]
    refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
    simp only []
    rw [gradNormSq_homExt_proj u hu b ξ.2, normSq_proj_unit u hu hb ξ.2]
    ring
  -- Split the integral by linearity; Rellich turns `∫|∇⟪b,u⟫|²` into `∫|∇u|²⟪b,u⟫²`.
  have h1 : ∫ ξ, (gradNormSq (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ↑ξ
              + 2 * (gradNormSq (homExt u) ↑ξ * ⟪b, u ↑ξ⟫ ^ 2)
              - gradNormSq (homExt u) ↑ξ)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (∫ ξ, (gradNormSq (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ↑ξ
               + 2 * (gradNormSq (homExt u) ↑ξ * ⟪b, u ↑ξ⟫ ^ 2))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - ∫ ξ, gradNormSq (homExt u) ↑ξ
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_sub (iGy.add iGy2) iG
  have h2 : ∫ ξ, (gradNormSq (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ↑ξ
               + 2 * (gradNormSq (homExt u) ↑ξ * ⟪b, u ↑ξ⟫ ^ 2))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (∫ ξ, gradNormSq (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) ↑ξ
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ∫ ξ, 2 * (gradNormSq (homExt u) ↑ξ * ⟪b, u ↑ξ⟫ ^ 2)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integral_add iGy iGy2
  rw [key, hJ, h1, h2, integral_const_mul, rellich_inner_link u hu hharm b]
  ring

/-- Over an orthonormal target basis, `∑_α ∫ |∇u|² ⟪b_α, u⟫² = E` (Parseval, `‖u‖ = 1`). -/
theorem sum_integral_gradNormSq_mul_inner_sq_orthonormalBasis {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ∑ α, (∫ ξ, gradNormSq (homExt u) ξ * ⟪b α, u ξ⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∫ ξ, gradNormSq (homExt u) ξ
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- Every sphere point is nonzero, so it lies in the domain of the degree-0 extension.
  have hmem : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  -- `|∇u|²` is continuous on the (compact) sphere subtype.
  have cG : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => gradNormSq (homExt u) ↑ξ) := by
    have h := continuousOn_gradInner hu.contDiffOn hu.contDiffOn isOpen_compl_singleton
    rw [funext (fun x => gradInner_self (homExt u) x)] at h
    exact h.comp_continuous continuous_subtype_val hmem
  -- Each summand `|∇u|² ⟪b_α, u⟫²` is continuous, hence integrable for the finite measure.
  have iGα : ∀ α, Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        gradNormSq (homExt u) ↑ξ * ⟪b α, u ↑ξ⟫ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    intro α
    have cyα : Continuous
        (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => (⟪b α, u ↑ξ⟫ : ℝ)) :=
      continuous_const.inner (continuous_sphere_restrict hu.contDiffOn.continuousOn)
    exact integrable_sphere_of_continuous d _ (cG.mul (cyα.pow 2))
  -- Swap `∑` and `∫` (each summand is integrable).
  have hswap : ∑ α, (∫ ξ, gradNormSq (homExt u) ξ * ⟪b α, u ξ⟫ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∫ ξ, ∑ α, gradNormSq (homExt u) ξ * ⟪b α, u ξ⟫ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (integral_finsetSum Finset.univ (fun α _ => iGα α)).symm
  rw [hswap]
  -- Pointwise Parseval: `∑_α |∇u|² ⟪b_α, u⟫² = |∇u|² ∑_α ⟪b_α, u⟫² = |∇u|² ‖u‖² = |∇u|²`.
  refine integral_congr_ae (Filter.Eventually.of_forall (fun ξ => ?_))
  simp only []
  have hnorm : ‖u ↑ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ↑ξ ξ.2)
  rw [← Finset.mul_sum, b.sum_sq_inner_right (u ↑ξ), hnorm, one_pow, mul_one]

/-- The Jacobi-form part of `eq:all`: `∑_α Q(W_{b_α}) = -(k - 2) E` for a harmonic link. -/
theorem shiftedJacobiForm_zero_sum_orthonormalBasis {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ∑ α, shiftedJacobiForm 0 u (linkTestField u (b α))
      = -((k : ℝ) - 2)
          * ∫ ξ, gradNormSq (homExt u) ξ
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  -- Each `b α` is a unit vector, so the unit child gives `Q(W_{b_α}) = 3 M_α - E` with
  -- `M_α = ∫ |∇u|² ⟪b_α, u⟫²` and `E = ∫ |∇u|²`.
  have hterm : ∀ α, shiftedJacobiForm 0 u (linkTestField u (b α))
      = 3 * (∫ ξ, gradNormSq (homExt u) ξ * ⟪b α, u ξ⟫ ^ 2
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - ∫ ξ, gradNormSq (homExt u) ξ
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun α => shiftedJacobiForm_zero_linkTestField_unit u hu hharm (b.norm_eq_one α)
  simp only [hterm]
  -- `∑_α (3 M_α - E) = 3 (∑_α M_α) - (k + 1) E = 3 E - (k + 1) E = -(k - 2) E`
  -- (the ONB child gives `∑_α M_α = E`).
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_integral_gradNormSq_mul_inner_sq_orthonormalBasis u hu b,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

/-- Pointwise Parseval identity for the paired fields: for an orthonormal basis `b` of `F`, a unit
vector `y` and any `m`, `∑_α ‖(b_α - ⟪y,b_α⟫ y) - (⟪m,y⟫ b_α - ⟪b_α,y⟫ m)‖²
= (N - 1) - 2(N - 1)⟪m,y⟫ + ‖m‖² + (N - 2)⟪m,y⟫²` with `N = dim F`. -/
theorem sum_normSq_linkTestField_pointwise {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ F)
    {y : F} (hy : ‖y‖ = 1) (m : F) :
    ∑ α, ‖(b α - ⟪y, b α⟫ • y) - (⟪m, y⟫ • b α - ⟪b α, y⟫ • m)‖ ^ 2
      = ((Fintype.card ι : ℝ) - 1) - 2 * ((Fintype.card ι : ℝ) - 1) * ⟪m, y⟫
        + ‖m‖ ^ 2 + ((Fintype.card ι : ℝ) - 2) * ⟪m, y⟫ ^ 2 := by
  -- Rewrite each paired vector as `(1 - ⟪m,y⟫) • b α + ⟪y, b α⟫ • (m - y)`.
  have hv : ∀ α, (b α - ⟪y, b α⟫ • y) - (⟪m, y⟫ • b α - ⟪b α, y⟫ • m)
      = (1 - ⟪m, y⟫) • b α + ⟪y, b α⟫ • (m - y) := by
    intro α
    rw [real_inner_comm y (b α)]
    module
  -- Expand the squared norm of that combination into Parseval-shaped products.
  have hexp : ∀ α, ‖(1 - ⟪m, y⟫) • b α + ⟪y, b α⟫ • (m - y)‖ ^ 2
      = (1 - ⟪m, y⟫) ^ 2 + 2 * (1 - ⟪m, y⟫) * (⟪y, b α⟫ * ⟪b α, m - y⟫)
        + ‖m - y‖ ^ 2 * ⟪y, b α⟫ ^ 2 := by
    intro α
    have hself : ‖(1 - ⟪m, y⟫) • b α + ⟪y, b α⟫ • (m - y)‖ ^ 2
        = ⟪(1 - ⟪m, y⟫) • b α + ⟪y, b α⟫ • (m - y),
            (1 - ⟪m, y⟫) • b α + ⟪y, b α⟫ • (m - y)⟫ := (real_inner_self_eq_norm_sq _).symm
    rw [hself]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm (b α) (m - y), real_inner_self_eq_norm_sq (b α), b.norm_eq_one α,
      real_inner_self_eq_norm_sq (m - y)]
    ring
  -- Parseval sums over the orthonormal basis (`‖y‖ = 1`).
  have hcross : ∑ α, (⟪y, b α⟫ : ℝ) * ⟪b α, m - y⟫ = ⟪y, m - y⟫ :=
    b.sum_inner_mul_inner y (m - y)
  have hpars : ∑ α, (⟪y, b α⟫ : ℝ) ^ 2 = 1 := by
    have h := b.sum_inner_mul_inner y y
    simp only [real_inner_self_eq_norm_sq, hy, one_pow] at h
    rw [← h]
    apply Finset.sum_congr rfl
    intro α _
    rw [sq, real_inner_comm y (b α)]
  -- Values of the two symbolic inner/norm terms using `‖y‖ = 1`.
  have hyw : (⟪y, m - y⟫ : ℝ) = ⟪m, y⟫ - 1 := by
    rw [inner_sub_right, real_inner_comm m y, real_inner_self_eq_norm_sq, hy, one_pow]
  have hww : ‖m - y‖ ^ 2 = ‖m‖ ^ 2 - 2 * ⟪m, y⟫ + 1 := by
    rw [norm_sub_sq_real, hy, one_pow]
  -- Split the sum of the three pieces; `∑ 1 = card`, `∑ cross = ⟪y, m - y⟫`, `∑ square = 1`.
  have hS1 : ∑ _α : ι, (1 - ⟪m, y⟫) ^ 2
      = (Fintype.card ι : ℝ) * (1 - ⟪m, y⟫) ^ 2 := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hS2 : ∑ α, 2 * (1 - ⟪m, y⟫) * (⟪y, b α⟫ * ⟪b α, m - y⟫)
      = 2 * (1 - ⟪m, y⟫) * ⟪y, m - y⟫ := by
    rw [← hcross, Finset.mul_sum]
  have hS3 : ∑ α, ‖m - y‖ ^ 2 * ⟪y, b α⟫ ^ 2 = ‖m - y‖ ^ 2 * 1 := by
    rw [← hpars, Finset.mul_sum]
  simp only [hv, hexp]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hS1, hS2, hS3, mul_one, hyw, hww]
  ring

/-- `∫ ⟪ū, u⟫ = ‖ū‖²` for the normalized sphere measure. -/
theorem integral_inner_sphereAverage {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : ContinuousOn (homExt u) {0}ᶜ) :
    ∫ ξ, ⟪sphereAverage u, u ξ⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ‖sphereAverage u‖ ^ 2 := by
  -- `u` restricted to the (compact) sphere is continuous, hence integrable for the finite measure.
  have hint : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ↑ξ)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (continuous_sphere_restrict hu)
  -- Pull the constant `ū` out of the integral (`integral_inner`); `∫ u = ū` by definition.
  calc ∫ ξ, ⟪sphereAverage u, u ξ⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ⟪sphereAverage u, ∫ ξ, u ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))⟫ :=
        integral_inner (𝕜 := ℝ) hint (sphereAverage u)
    _ = ⟪sphereAverage u, sphereAverage u⟫ := rfl
    _ = ‖sphereAverage u‖ ^ 2 := real_inner_self_eq_norm_sq _

/-- The `L²` part of `eq:all`: `∑_α ∫ ‖W_{b_α}‖² = k (1 - B) - (k - 1)(B - ∫ ⟪ū, u⟫²)`. -/
theorem sum_integral_normSq_linkTestField_orthonormalBasis {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ∑ α, ∫ ξ, ‖linkTestField u (b α) ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (k : ℝ) * (1 - ‖sphereAverage u‖ ^ 2)
        - ((k : ℝ) - 1)
            * (‖sphereAverage u‖ ^ 2
               - ∫ ξ, ⟪sphereAverage u, u ξ⟫ ^ 2
                   ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  -- Continuity of `ξ ↦ u ξ` on the sphere, from smoothness of the degree-0 extension.
  have hucont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  -- Each paired field is continuous on the sphere (link-variation child + restriction), hence
  -- `‖W_{b α}‖²` is integrable for the finite sphere measure.
  have hWcont : ∀ α, Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => linkTestField u (b α) ξ) :=
    fun α => continuous_sphere_restrict (linkTestField_isLinkVariation u hu (b α)).1.continuousOn
  have hWint : ∀ α, Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => ‖linkTestField u (b α) ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun α => integrable_sphere_of_continuous d _ ((hWcont α).norm.pow 2)
  -- Continuity / integrability of `ξ ↦ ⟪ū, u ξ⟫` and its square.
  have hscont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => (⟪sphereAverage u, u ξ⟫ : ℝ)) :=
    continuous_const.inner hucont
  have hsint : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => (⟪sphereAverage u, u ξ⟫ : ℝ))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ hscont
  have hs2int : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        (⟪sphereAverage u, u ξ⟫ : ℝ) ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hscont.pow 2)
  -- Pointwise Parseval (unit `u ξ`, `m = ū`, `card = k + 1`): the paired fields sum to an
  -- affine–quadratic in `⟪ū, u ξ⟫`.
  have hptwise : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (∑ α, ‖linkTestField u (b α) ξ‖ ^ 2)
        = ((k : ℝ) + ‖sphereAverage u‖ ^ 2)
          + (-(2 * (k : ℝ))) * ⟪sphereAverage u, u ξ⟫
          + ((k : ℝ) - 1) * ⟪sphereAverage u, u ξ⟫ ^ 2 := by
    intro ξ
    have hy : ‖u (ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere (ξ : EuclideanSpace ℝ (Fin (d + 1))) ξ.2)
    have key := sum_normSq_linkTestField_pointwise b hy (sphereAverage u)
    simp only [linkTestField]
    rw [key]
    push_cast [Fintype.card_fin]
    ring
  -- Swap `∑`/`∫`, substitute the pointwise identity, then split by linearity: with the normalized
  -- (probability) measure, `∫ 1 = 1` and `∫ ⟪ū, u⟫ = ‖ū‖²` (child), leaving `∫ ⟪ū, u⟫²` symbolic.
  calc ∑ α, ∫ ξ, ‖linkTestField u (b α) ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, (∑ α, ‖linkTestField u (b α) ξ‖ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
        (integral_finsetSum Finset.univ (fun α _ => hWint α)).symm
    _ = ∫ ξ, (((k : ℝ) + ‖sphereAverage u‖ ^ 2)
              + (-(2 * (k : ℝ))) * ⟪sphereAverage u, u ξ⟫
              + ((k : ℝ) - 1) * ⟪sphereAverage u, u ξ⟫ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
        integral_congr_ae (Filter.Eventually.of_forall hptwise)
    _ = ∫ ξ, (((k : ℝ) + ‖sphereAverage u‖ ^ 2)
              + (-(2 * (k : ℝ))) * ⟪sphereAverage u, u ξ⟫)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        + ∫ ξ, (((k : ℝ) - 1) * ⟪sphereAverage u, u ξ⟫ ^ 2)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
        integral_add
          ((integrable_const ((k : ℝ) + ‖sphereAverage u‖ ^ 2)).add
            (hsint.const_mul (-(2 * (k : ℝ)))))
          (hs2int.const_mul ((k : ℝ) - 1))
    _ = (((k : ℝ) + ‖sphereAverage u‖ ^ 2)
          + (-(2 * (k : ℝ))) * ∫ ξ, ⟪sphereAverage u, u ξ⟫
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ((k : ℝ) - 1) * ∫ ξ, ⟪sphereAverage u, u ξ⟫ ^ 2
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
        rw [integral_add (integrable_const ((k : ℝ) + ‖sphereAverage u‖ ^ 2))
              (hsint.const_mul (-(2 * (k : ℝ)))),
          integral_const, integral_const_mul, integral_const_mul, probReal_univ, one_smul]
    _ = (k : ℝ) * (1 - ‖sphereAverage u‖ ^ 2)
        - ((k : ℝ) - 1)
            * (‖sphereAverage u‖ ^ 2
               - ∫ ξ, ⟪sphereAverage u, u ξ⟫ ^ 2
                   ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
        rw [integral_inner_sphereAverage u hu.contDiffOn.continuousOn]
        ring

/-- `eq:all` (general `d`, `k`, shift `h`): the sum of the shifted Jacobi forms of the paired
fields over an orthonormal target basis. -/
theorem shiftedJacobiForm_sum_orthonormalBasis {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ)
    (b : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ∑ α, shiftedJacobiForm h u (linkTestField u (b α))
      = (k : ℝ) * h * (1 - ‖sphereAverage u‖ ^ 2)
        - ((k : ℝ) - 2)
            * (∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - h * ((k : ℝ) - 1)
            * (‖sphereAverage u‖ ^ 2
               - ∫ ξ, ⟪sphereAverage u, u ξ⟫ ^ 2
                   ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  -- `H_h(W) = Q(W) + h ∫‖W‖²` for each paired field (smoothness from the link-variation child).
  have hsplit : ∀ α, shiftedJacobiForm h u (linkTestField u (b α))
      = shiftedJacobiForm 0 u (linkTestField u (b α))
        + h * ∫ ξ, ‖linkTestField u (b α) ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun α =>
    shiftedJacobiForm_hShift_eq h hu.contDiffOn
      (linkTestField_isLinkVariation u hu (b α)).1
  -- Split the sum into the Jacobi-form part and the `L²` part.
  have key : ∑ α, shiftedJacobiForm h u (linkTestField u (b α))
      = (∑ α, shiftedJacobiForm 0 u (linkTestField u (b α)))
        + h * ∑ α, ∫ ξ, ‖linkTestField u (b α) ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun α _ => hsplit α
  rw [key, shiftedJacobiForm_zero_sum_orthonormalBasis u hu hharm b,
    sum_integral_normSq_linkTestField_orthonormalBasis u hu b]
  ring

/-- Cauchy–Schwarz: `∫ ⟪ū, u⟫² ≤ ‖ū‖²` for a sphere-valued link. -/
theorem sphere_integral_inner_average_sq_le {d k : ℕ}
    (u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1)))
    (hu : IsSmoothLink d k u) :
    ∫ ξ, ⟪sphereAverage u, u ξ⟫ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      ≤ ‖sphereAverage u‖ ^ 2 := by
  -- `ξ ↦ ⟪ū, u ξ⟫` is continuous on the (compact) sphere subtype, so its square is integrable.
  have hscont : Continuous
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => (⟪sphereAverage u, u ↑ξ⟫ : ℝ)) :=
    continuous_const.inner (continuous_sphere_restrict hu.contDiffOn.continuousOn)
  have hint : Integrable
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        (⟪sphereAverage u, u ↑ξ⟫ : ℝ) ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hscont.pow 2)
  -- Pointwise Cauchy–Schwarz with `‖u ξ‖ = 1` on the sphere: `⟪ū, u ξ⟫² ≤ ‖ū‖²`.
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (⟪sphereAverage u, u ↑ξ⟫ : ℝ) ^ 2 ≤ ‖sphereAverage u‖ ^ 2 := by
    intro ξ
    have hnorm : ‖u (↑ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ↑ξ ξ.2)
    have hcs : |(⟪sphereAverage u, u ↑ξ⟫ : ℝ)| ≤ ‖sphereAverage u‖ * ‖u ↑ξ‖ :=
      abs_real_inner_le_norm _ _
    have hsq : (⟪sphereAverage u, u ↑ξ⟫ : ℝ) ^ 2 ≤ (‖sphereAverage u‖ * ‖u ↑ξ‖) ^ 2 := by
      have hpow := pow_le_pow_left₀ (abs_nonneg (⟪sphereAverage u, u ↑ξ⟫ : ℝ)) hcs 2
      rwa [sq_abs] at hpow
    rwa [hnorm, mul_one] at hsq
  -- Integrate the pointwise bound against the probability measure.
  calc ∫ ξ, ⟪sphereAverage u, u ξ⟫ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      ≤ ∫ _ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, ‖sphereAverage u‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
        integral_mono hint (integrable_const (‖sphereAverage u‖ ^ 2)) hpt
    _ = ‖sphereAverage u‖ ^ 2 := by rw [integral_const, probReal_univ, one_smul]

/-- `eq:all` for `d = k = 3`: `E ≤ 3 (1 - ‖ū‖²)`. -/
theorem energy_le_three_c_d3 (u : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
    (hu : IsStableLink 3 3 u) :
    ∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin 4)))
      ≤ 3 * (1 - ‖sphereAverage u‖ ^ 2) := by
  -- The standard orthonormal target basis `(b_α)` of `ℝ⁴`.
  set b : OrthonormalBasis (Fin 4) ℝ (EuclideanSpace ℝ (Fin 4)) :=
    EuclideanSpace.basisFun (Fin 4) ℝ with hb
  -- The shift for `d = 3` is `h = (3 - 1)² / 4 = 1`.
  have hsh : hShift 3 = (1 : ℝ) := by rw [hShift]; norm_num
  -- `eq:all` for `d = k = 3` with shift `hShift 3`.
  have hiden := shiftedJacobiForm_sum_orthonormalBasis (d := 3) (k := 3) u
    hu.toIsSmoothLink hu.harmonic (hShift 3) b
  -- Each paired field is an admissible variation, so stability makes each summand `≥ 0`.
  have hnn : (0 : ℝ) ≤ ∑ α, shiftedJacobiForm (hShift 3) u (linkTestField u (b α)) :=
    Finset.sum_nonneg fun α _ =>
      hu.stable _ (linkTestField_isLinkVariation u hu.toIsSmoothLink (b α))
  -- Cauchy–Schwarz: `∫ ⟪ū, u⟫² ≤ ‖ū‖²`.
  have hCS := sphere_integral_inner_average_sq_le (d := 3) (k := 3) u hu.toIsSmoothLink
  rw [hsh] at hiden hnn
  push_cast at hiden
  linarith [hiden, hnn, hCS]

end HarmonicMap
