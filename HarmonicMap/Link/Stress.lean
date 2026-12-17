module

public import HarmonicMap.Link.Conformal

/-!
# The stress identities: `eq:stress`

`main.tex` `lem:pairs`, lines 376–377 and 397–401, for a smooth harmonic link and an arbitrary
direction `a`: `2 ∫ |Z_a|² + (d - 1) ∫ |∇u|² ⟨ξ, a⟩² = |a|² ∫ |∇u|²` and
`∫ |∇u|² ⟨u, b⟩ ⟨ξ, a⟩ = d / (d + 1) ⟨A a, b⟩`. The paper pairs the divergence-free stress tensor
with the derivative of `ξ_i ∇ξ_i`; here the harmonic equation is tested against the tangent field
`⟨ξ, a⟩ Z_a`, which needs only Green's identity. The summed forms with `a = Aᵗ b_α` replace the
singular vector bases of `pr:low`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {d k : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}

/-- `∫ |Z_a|² = -½ ∫ ⟨ξ, a⟩ ∂_a |∇U|²`: the harmonic equation tested against `⟨ξ, a⟩ Z_a`. -/
theorem integral_normSq_conformalField (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = -(1 / 2) * ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫
          * fderiv ℝ (gradNormSq (homExt u)) ξ a
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hZ := conformalField_isLinkVariation hu a
  have hne : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (ξ : EuclideanSpace ℝ (Fin (d + 1))) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  have hGs : ContDiffOn ℝ ∞ (gradNormSq (homExt u)) {0}ᶜ :=
    contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton
  -- The test field `X = ⟨x, a⟩ Z_a` is its own degree-0 extension off the origin.
  have hXs : ContDiffOn ℝ ∞ (fun x => (⟪x, a⟫ : ℝ) • conformalField u a x)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    (contDiff_id.inner ℝ contDiff_const).contDiffOn.smul
      (contDiffOn_conformalField hu.contDiffOn a)
  have hXh : Set.EqOn (homExt fun x => (⟪x, a⟫ : ℝ) • conformalField u a x)
      (fun x => (⟪x, a⟫ : ℝ) • conformalField u a x)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    homExt_eqOn_of_homogeneous fun c hc x => by
      rw [conformalField_smul u a hc, real_inner_smul_left, smul_smul]
      congr 1
      field_simp
  have hgreen := sphere_green_identity d u _ hu.contDiffOn (contDiffOn_homExt_of_contDiffOn hXs)
  -- Right side: `Δu` is normal and the test field is tangent.
  have hrhs : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (⟪Δ (homExt u) ξ, (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ : ℝ)
        • conformalField u a ξ⟫ : ℝ) = 0 := fun ξ => by
    have h1 := eq_neg_of_add_eq_zero_left (hharm ξ ξ.2)
    have h2 : homExt u ξ = u ξ := by simp [homExt]
    rw [h1, h2, inner_neg_left, real_inner_smul_left, real_inner_smul_right, hZ.2 ξ ξ.2]
    ring
  -- Left side: the pointwise identity.
  have hlhs : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      gradInner (homExt u) (homExt fun x => (⟪x, a⟫ : ℝ) • conformalField u a x) ξ
        = ‖conformalField u a ξ‖ ^ 2 + 1 / 2 * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫
            * fderiv ℝ (gradNormSq (homExt u)) ξ a) := fun ξ => by
    have hev : homExt (fun x => (⟪x, a⟫ : ℝ) • conformalField u a x)
        =ᶠ[nhds (ξ : EuclideanSpace ℝ (Fin (d + 1)))]
        fun x => (⟪x, a⟫ : ℝ) • conformalField u a x :=
      hXh.eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds (hne ξ))
    rw [← gradInner_inner_smul_conformalField hu.contDiffOn a (hne ξ)]
    simp only [gradInner, hev.fderiv_eq]
  simp only [hrhs, hlhs, integral_zero, neg_zero] at hgreen
  have c1 : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      conformalField u a ξ := continuous_sphere_restrict hZ.1.continuousOn
  have c3 : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have c4 : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      fderiv ℝ (gradNormSq (homExt u)) ξ a :=
    ((hGs.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply
      continuousOn_const).comp_continuous continuous_subtype_val hne
  have i1 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ‖conformalField u a ξ‖ ^ 2) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (c1.norm.pow 2)
  have i2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      1 / 2 * ((⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ : ℝ)
        * fderiv ℝ (gradNormSq (homExt u)) ξ a))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (continuous_const.mul (c3.mul c4))
  rw [integral_add i1 i2, integral_const_mul] at hgreen
  linarith

/-- `∫ ⟨ξ, a⟩ ∂_a |∇U|² = (d - 1) ∫ |∇u|² ⟨ξ, a⟩² - |a|² ∫ |∇u|²`. No harmonicity is needed. -/
theorem integral_inner_mul_fderiv_gradNormSq (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (a : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ * fderiv ℝ (gradNormSq (homExt u)) ξ a
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ((d : ℝ) - 1) * (∫ ξ, gradNormSq (homExt u) ξ
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - ‖a‖ ^ 2 * ∫ ξ, gradNormSq (homExt u) ξ
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hne : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (ξ : EuclideanSpace ℝ (Fin (d + 1))) ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  have hGs : ContDiffOn ℝ ∞ (gradNormSq (homExt u)) {0}ᶜ :=
    contDiffOn_gradNormSq hu isOpen_compl_singleton
  have hg : ContDiffOn ℝ ∞ (homExt fun x => (⟪x, a⟫ : ℝ) * gradNormSq (homExt u) x)
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    contDiffOn_homExt_of_contDiffOn ((contDiff_id.inner ℝ contDiff_const).contDiffOn.mul hGs)
  have h1 := sphere_integral_fderiv_homExt_apply hg a
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      fderiv ℝ (homExt fun x => (⟪x, a⟫ : ℝ) * gradNormSq (homExt u) x) ξ a
        = (‖a‖ ^ 2 * gradNormSq (homExt u) ξ + ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫
              * fderiv ℝ (gradNormSq (homExt u)) ξ a)
          + gradNormSq (homExt u) ξ * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ ^ 2 :=
    fun ξ => fderiv_homExt_inner_mul_gradNormSq hu a ξ.2
  have hpt2 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ : ℝ)
          * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ * gradNormSq (homExt u) ξ)
        = gradNormSq (homExt u) ξ * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ ^ 2 :=
    fun ξ => by ring
  simp only [hpt, hpt2] at h1
  have c2 : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt u) ξ := hGs.continuousOn.comp_continuous continuous_subtype_val hne
  have c3 : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have c4 : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      fderiv ℝ (gradNormSq (homExt u)) ξ a :=
    ((hGs.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)).clm_apply
      continuousOn_const).comp_continuous continuous_subtype_val hne
  have i1 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ‖a‖ ^ 2 * gradNormSq (homExt u) ξ) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (continuous_const.mul c2)
  have i2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ : ℝ) * fderiv ℝ (gradNormSq (homExt u)) ξ a)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (c3.mul c4)
  have i3 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt u) ξ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ : ℝ) ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (c2.mul (c3.pow 2))
  rw [integral_add (f := fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ‖a‖ ^ 2 * gradNormSq (homExt u) ξ + (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ : ℝ)
        * fderiv ℝ (gradNormSq (homExt u)) ξ a) (i1.add i2) i3,
    integral_add i1 i2, integral_const_mul] at h1
  linarith

/-- `eq:stress`, first identity, in an arbitrary direction `a`. -/
theorem conformalField_stress (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a : EuclideanSpace ℝ (Fin (d + 1))) :
    2 * (∫ ξ, ‖conformalField u a ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ((d : ℝ) - 1) * (∫ ξ, gradNormSq (homExt u) ξ
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ‖a‖ ^ 2 * ∫ ξ, gradNormSq (homExt u) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  rw [integral_normSq_conformalField hu hharm a,
    integral_inner_mul_fderiv_gradNormSq hu.contDiffOn a]
  ring

/-- `eq:stress`, second identity: `∫ |∇u|² ⟨u, b⟩ ⟨ξ, a⟩ = d / (d + 1) ⟨A a, b⟩`. -/
theorem integral_gradNormSq_mul_inner_mul_inner (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (a : EuclideanSpace ℝ (Fin (d + 1)))
    (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, gradNormSq (homExt u) ξ * (⟪u ξ, b⟫ * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (d : ℝ) / (d + 1) * ⟪firstHarmonic u a, b⟫ := by
  have hy : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪b, u ζ⟫ : ℝ))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    contDiffOn_homExt_CLM_comp (innerSL ℝ b) hu.contDiffOn
  have hl : ContDiffOn ℝ ∞ (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪a, x⟫ : ℝ))
      {0}ᶜ := contDiffOn_homExt_of_contDiffOn (innerSL ℝ a).contDiff.contDiffOn
  have g1 := sphere_green_identity d _ _ hy hl
  have g2 := sphere_green_identity d _ _ hl hy
  simp only [gradInner_comm (homExt fun ζ => (⟪b, u ζ⟫ : ℝ))] at g1
  rw [g2, neg_inj] at g1
  have e1 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (⟪Δ (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪a, x⟫ : ℝ)) ξ,
        (⟪b, u ξ⟫ : ℝ)⟫ : ℝ)
        = -(d : ℝ) * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫ * ⟪u ξ, b⟫) := fun ξ => by
    have h3 := laplacian_homExt_linear (innerSL ℝ a) (ξ : EuclideanSpace ℝ (Fin (d + 1))) ξ.2
    simp only [innerSL_apply_apply, finrank_euclideanSpace_fin] at h3
    rw [h3, real_inner_comm _ a, real_inner_comm _ b]
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    push_cast
    ring
  have e2 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (⟪Δ (homExt fun ζ => (⟪b, u ζ⟫ : ℝ)) (ξ : EuclideanSpace ℝ (Fin (d + 1))),
        (⟪a, (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ)⟫ : ℝ)
        = -(gradNormSq (homExt u) ξ
            * (⟪u ξ, b⟫ * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a⟫)) := fun ξ => by
    have h3 := laplacian_homExt_CLM_comp_link u hu hharm (innerSL ℝ b)
      (ξ : EuclideanSpace ℝ (Fin (d + 1))) ξ.2
    simp only [innerSL_apply_apply] at h3
    rw [h3, real_inner_comm _ a, real_inner_comm _ b]
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    ring
  simp only [e1, e2, integral_const_mul, integral_neg] at g1
  rw [sphere_integral_inner_mul_inner hu.contDiffOn a b] at g1
  have hd : (d : ℝ) + 1 ≠ 0 := by positivity
  field_simp at g1 ⊢
  linarith

/-- The first stress identity summed over the directions `Aᵗ b_α`, for a linear `A`. -/
theorem conformalField_stress_sum {ι : Type*} [Fintype ι] (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1))
    (A : EuclideanSpace ℝ (Fin (d + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)))
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    2 * (∑ α, ∫ ξ, ‖conformalField u (ContinuousLinearMap.adjoint A (b α)) ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ((d : ℝ) - 1) * (∫ ξ, gradNormSq (homExt u) ξ * ‖A ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (∑ α, ‖ContinuousLinearMap.adjoint A (b α)‖ ^ 2) * ∫ ξ, gradNormSq (homExt u) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hG : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt u) ξ :=
    (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  have h1 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      gradNormSq (homExt u) ξ * ‖A ξ‖ ^ 2 = ∑ α, gradNormSq (homExt u) ξ
        * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), ContinuousLinearMap.adjoint A (b α)⟫ : ℝ) ^ 2 :=
    fun ξ => by
      rw [← Finset.mul_sum, ← b.sum_sq_inner_left (A ξ)]
      simp only [ContinuousLinearMap.adjoint_inner_right]
  simp only [h1]
  rw [integral_finsetSum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    Finset.sum_mul]
  · exact Finset.sum_congr rfl fun α _ => conformalField_stress hu hharm _
  · intro α _
    exact integrable_sphere_of_continuous d _
      (hG.mul ((continuous_subtype_val.inner continuous_const).pow 2))

/-- `∫ |∇u|² u · v = d ∫ |v|²` for `v = firstHarmonic u`. -/
theorem integral_gradNormSq_mul_inner_firstHarmonic (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) :
    ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, firstHarmonic u ξ⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = (d : ℝ) * ∫ ξ, ‖firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  set b : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1))) :=
    EuclideanSpace.basisFun (Fin (k + 1)) ℝ
  have hG : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt u) ξ :=
    (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  have hc : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have h1 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      gradNormSq (homExt u) ξ * ⟪u ξ, firstHarmonic u ξ⟫
        = ∑ α, gradNormSq (homExt u) ξ * ((⟪u ξ, b α⟫ : ℝ) *
            ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))),
              ContinuousLinearMap.adjoint (firstHarmonic u) (b α)⟫) := fun ξ => by
    rw [← Finset.mul_sum, ← b.sum_inner_mul_inner (u ξ) (firstHarmonic u ξ)]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm (b α) (firstHarmonic u ξ)]
  have h2 : ∀ α, (⟪firstHarmonic u (ContinuousLinearMap.adjoint (firstHarmonic u) (b α)), b α⟫ : ℝ)
      = ‖ContinuousLinearMap.adjoint (firstHarmonic u) (b α)‖ ^ 2 := fun α => by
    rw [← ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
  simp only [h1]
  rw [integral_finsetSum]
  · simp only [integral_gradNormSq_mul_inner_mul_inner hu hharm, h2]
    rw [← Finset.mul_sum, sum_normSq_adjoint_eq_sphere_integral]
    field_simp
  · intro α _
    exact integrable_sphere_of_continuous d _ (hG.mul ((hc.inner continuous_const).mul
      (continuous_subtype_val.inner continuous_const)))

/-- `(d ∫ |v|²)² ≤ (∫ |∇u|²) (∫ |∇u|² |v|²)` for `v = firstHarmonic u` (`main.tex` line 423). -/
theorem sq_integral_normSq_firstHarmonic_le (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) :
    ((d : ℝ) * ∫ ξ, ‖firstHarmonic u ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) ^ 2
      ≤ (∫ ξ, gradNormSq (homExt u) ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        * ∫ ξ, gradNormSq (homExt u) ξ * ‖firstHarmonic u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hG : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradNormSq (homExt u) ξ :=
    (contDiffOn_gradNormSq hu.contDiffOn isOpen_compl_singleton).continuousOn.comp_continuous
      continuous_subtype_val fun ξ => by simpa using ne_zero_of_mem_unit_sphere ξ
  have hG0 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1, 0 ≤ gradNormSq (homExt u) ξ :=
    fun ξ => Finset.sum_nonneg fun _ _ => by positivity
  have hc : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hA : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      firstHarmonic u ξ := (firstHarmonic u).continuous.comp continuous_subtype_val
  rw [← integral_gradNormSq_mul_inner_firstHarmonic hu hharm]
  refine (sphere_sq_integral_mul_le hG (hc.inner hA) hG0).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (integral_nonneg hG0)
  refine integral_mono (integrable_sphere_of_continuous d _ (hG.mul ((hc.inner hA).pow 2)))
    (integrable_sphere_of_continuous d _ (hG.mul (hA.norm.pow 2))) fun ξ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (hG0 ξ)
  have h1 := abs_real_inner_le_norm (u ξ) (firstHarmonic u ξ)
  rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_mul] at h1
  exact sq_le_sq' (by linarith [neg_abs_le (⟪u ξ, firstHarmonic u ξ⟫ : ℝ)])
    ((le_abs_self _).trans h1)

end HarmonicMap
