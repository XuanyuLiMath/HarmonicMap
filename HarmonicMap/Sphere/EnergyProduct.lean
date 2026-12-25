module

public import HarmonicMap.Analysis.L2Parseval
public import HarmonicMap.Sphere.Parseval
public import HarmonicMap.Sphere.Moments
public import HarmonicMap.Calculus.ConformalField

/-!
# The energy of `⟨ξ, e⟩ g` on the sphere

`∫ |∇(x g)|² = -∫ x² g Δg + ∫ (1 - x²) g²` for `x = ⟨ξ, e⟩`, `|e| = 1` (`main.tex` line 593).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace ENNReal

@[expose] public section

namespace HarmonicMap

/-- The pointwise Leibniz split of the Dirichlet density of a product of two scalar fields:
`|∇(φ G)|² = ⟨∇G, ∇(φ² G)⟩ + G² |∇φ|²`, computed in the standard orthonormal basis. -/
theorem gradNormSq_mul_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ G : E → ℝ} {ξ : E}
    (hφ : DifferentiableAt ℝ φ ξ) (hG : DifferentiableAt ℝ G ξ) :
    gradNormSq (fun ζ => φ ζ * G ζ) ξ
      = gradInner G (fun ζ => φ ζ ^ 2 * G ζ) ξ + G ξ ^ 2 * gradNormSq φ ξ := by
  have hφ2 : DifferentiableAt ℝ (fun ζ => φ ζ ^ 2) ξ := by
    have hrw : (fun ζ => φ ζ ^ 2) = fun ζ => φ ζ * φ ζ := funext fun ζ => pow_two (φ ζ)
    rw [hrw]; exact hφ.mul hφ
  simp only [gradNormSq, gradInner]
  set b := stdOrthonormalBasis ℝ E with hb
  have hd1 : ∀ i, fderiv ℝ (fun ζ => φ ζ * G ζ) ξ (b i)
      = φ ξ * fderiv ℝ G ξ (b i) + G ξ * fderiv ℝ φ ξ (b i) := by
    intro i
    rw [fderiv_fun_mul hφ hG]
    simp only [add_apply, smul_apply, smul_eq_mul]
  have hdsq : ∀ i, fderiv ℝ (fun ζ => φ ζ ^ 2) ξ (b i) = 2 * φ ξ * fderiv ℝ φ ξ (b i) := by
    intro i
    have hrw : (fun ζ => φ ζ ^ 2) = fun ζ => φ ζ * φ ζ := funext fun ζ => pow_two (φ ζ)
    rw [hrw, fderiv_fun_mul hφ hφ]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hd2 : ∀ i, fderiv ℝ (fun ζ => φ ζ ^ 2 * G ζ) ξ (b i)
      = φ ξ ^ 2 * fderiv ℝ G ξ (b i) + G ξ * (2 * φ ξ * fderiv ℝ φ ξ (b i)) := by
    intro i
    rw [fderiv_fun_mul hφ2 hG]
    simp only [add_apply, smul_apply, smul_eq_mul, hdsq i]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd1 i, hd2 i]
  simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
  ring

/-- The derivative of the degree-0 extension of a linear coordinate, on the unit sphere:
`D(homExt ⟨·, a⟩)(ξ) v = ⟨v, a⟩ - ⟨ξ, v⟩ ⟨ξ, a⟩` (the projection off the radial direction). -/
private theorem fderiv_homExt_inner_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (a : E) {ξ : E} (hξ : ξ ∈ sphere (0 : E) 1) (v : E) :
    fderiv ℝ (homExt fun x => (⟪x, a⟫ : ℝ)) ξ v = ⟪v, a⟫ - ⟪ξ, v⟫ * ⟪ξ, a⟫ := by
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by intro h; rw [h, norm_zero] at hξ1; exact zero_ne_one hξ1
  have hξn : ‖ξ‖ ≠ 0 := by rw [hξ1]; exact one_ne_zero
  have hξsq : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hξn
  have hfun : (homExt fun x => (⟪x, a⟫ : ℝ)) = fun y : E => ‖y‖⁻¹ * (⟪y, a⟫ : ℝ) := by
    funext x; simp only [homExt]; rw [real_inner_smul_left]
  have hP : HasFDerivAt (fun y : E => (⟪y, a⟫ : ℝ)) (innerSL ℝ a) ξ := by
    have hfe : (fun y : E => (⟪y, a⟫ : ℝ)) = ⇑(innerSL ℝ a) := by
      funext y; rw [innerSL_apply_apply]; exact real_inner_comm a y
    rw [hfe]; exact (innerSL ℝ a).hasFDerivAt
  have hNorm : HasFDerivAt (fun y : E => ‖y‖)
      ((1 / (2 * Real.sqrt (‖ξ‖ ^ 2))) • (2 • innerSL ℝ ξ)) ξ := by
    have e1 : (fun y : E => ‖y‖) = fun y : E => Real.sqrt (‖y‖ ^ 2) := by
      funext y; rw [Real.sqrt_sq (norm_nonneg y)]
    rw [e1]; exact (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.sqrt hξsq
  have hN : HasFDerivAt (fun y : E => (‖y‖)⁻¹)
      ((-(‖ξ‖ ^ 2)⁻¹) • ((1 / (2 * Real.sqrt (‖ξ‖ ^ 2))) • (2 • innerSL ℝ ξ))) ξ :=
    (hasDerivAt_inv hξn).comp_hasFDerivAt ξ hNorm
  have hmul : HasFDerivAt (homExt fun x => (⟪x, a⟫ : ℝ))
      ((‖ξ‖)⁻¹ • innerSL ℝ a
        + (⟪ξ, a⟫ : ℝ) • ((-(‖ξ‖ ^ 2)⁻¹)
            • ((1 / (2 * Real.sqrt (‖ξ‖ ^ 2))) • (2 • innerSL ℝ ξ)))) ξ := by
    rw [hfun]; exact hN.mul hP
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hξ1, one_pow,
    Real.sqrt_one, inv_one, mul_one, one_mul, nsmul_eq_mul, Nat.cast_ofNat]
  rw [real_inner_comm a v]
  ring

/-- The energy of `⟨ξ, e⟩ g` (the product rule behind the diagonal term of `[X, x] = 1 - x²`,
`main.tex` line 593): `∫ |∇(x g)|² = -∫ x² g Δg + ∫ (1 - x²) g²` for a unit vector `e`. -/
theorem sphere_energy_inner_mul {d : ℕ} {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1)
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    ∫ ξ, gradNormSq (homExt fun ζ => ⟪ζ, e⟫ * g ζ) ξ
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = -(∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * (g ξ * Δ (homExt g) ξ)
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ∫ ξ, (1 - ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2) * g ξ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  set μ := sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))) with hμ
  -- Smoothness of the linear coordinate `⟨·, e⟩` and of the test field `⟨·, e⟩² g`.
  have hXcd : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e⟫ : ℝ)) := by
    have hfe : (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e⟫ : ℝ)) = ⇑(innerSL ℝ e) := by
      funext x; rw [innerSL_apply_apply]; exact real_inner_comm e x
    rw [hfe]; exact (innerSL ℝ e).contDiff
  have hX : ContDiffOn ℝ ∞ (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e⟫ : ℝ)) {0}ᶜ :=
    contDiffOn_homExt_of_contDiffOn hXcd.contDiffOn
  have hg' : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪ζ, e⟫ : ℝ) ^ 2 * g ζ) {0}ᶜ := by
    have hrfl : (homExt fun ζ => (⟪ζ, e⟫ : ℝ) ^ 2 * g ζ)
        = fun ζ => (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e⟫ : ℝ)) ζ) ^ 2
            * homExt g ζ := rfl
    rw [hrfl]; exact (hX.pow 2).mul hg
  -- Green's identity with the two fields `g` and `⟨·, e⟩² g`.
  have hGreen := sphere_green_identity d g (fun ζ => (⟪ζ, e⟫ : ℝ) ^ 2 * g ζ) hg hg'
  rw [← hμ] at hGreen
  -- Integrability of the two summands on the compact sphere.
  have hIA : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      gradInner (homExt g) (homExt fun ζ => (⟪ζ, e⟫ : ℝ) ^ 2 * g ζ) ↑ξ) μ :=
    integrable_sphere_of_continuousOn d _ (continuousOn_gradInner hg hg' isOpen_compl_singleton)
  have cg : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ↑ξ) :=
    continuous_sphere_restrict hg.continuousOn
  have cx : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have hIB : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (1 - ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2) * g ↑ξ ^ 2) μ :=
    integrable_sphere_of_continuous d _ ((continuous_const.sub (cx.pow 2)).mul (cg.pow 2))
  -- The pointwise energy identity on the sphere.
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      gradNormSq (homExt fun ζ => ⟪ζ, e⟫ * g ζ) ↑ξ
        = gradInner (homExt g) (homExt fun ζ => (⟪ζ, e⟫ : ℝ) ^ 2 * g ζ) ↑ξ
          + (1 - ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2) * g ↑ξ ^ 2 := by
    intro ξ
    have hξ1 : ‖(↑ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hξmem : (↑ξ : EuclideanSpace ℝ (Fin (d + 1))) ∈ ({0}ᶜ : Set _) := by
      simpa using ne_zero_of_mem_unit_sphere ξ
    have hφd : DifferentiableAt ℝ
        (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e⟫ : ℝ)) ↑ξ :=
      (hX.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hξmem)
    have hGd : DifferentiableAt ℝ (homExt g) ↑ξ :=
      (hg.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hξmem)
    have hGξ : homExt g ↑ξ = g ↑ξ := by simp only [homExt]; rw [hξ1, inv_one, one_smul]
    have hkeyA : gradNormSq (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e⟫ : ℝ)) ↑ξ
        = 1 - ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 := by
      rw [← gradInner_self (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e⟫ : ℝ)) ↑ξ,
        gradInner_homExt_inner_right hX e ξ.2, fderiv_homExt_inner_apply e ξ.2 e,
        real_inner_self_eq_norm_sq, he]
      ring
    have hgi : gradInner (homExt g)
          (fun ζ => (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e⟫ : ℝ)) ζ) ^ 2
            * homExt g ζ) ↑ξ
        = gradInner (homExt g) (homExt fun ζ => (⟪ζ, e⟫ : ℝ) ^ 2 * g ζ) ↑ξ := rfl
    calc gradNormSq (homExt fun ζ => ⟪ζ, e⟫ * g ζ) ↑ξ
        = gradInner (homExt g)
              (fun ζ => (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e⟫ : ℝ)) ζ) ^ 2
                * homExt g ζ) ↑ξ
            + homExt g ↑ξ ^ 2
              * gradNormSq (homExt fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, e⟫ : ℝ)) ↑ξ :=
          gradNormSq_mul_eq hφd hGd
      _ = gradInner (homExt g) (homExt fun ζ => (⟪ζ, e⟫ : ℝ) ^ 2 * g ζ) ↑ξ
            + (1 - ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2) * g ↑ξ ^ 2 := by
          rw [hgi, hGξ, hkeyA]; ring
  -- Rewriting Green's right-hand side into the target shape.
  have hfirst : (∫ ξ, ⟪Δ (homExt g) (↑ξ : EuclideanSpace ℝ (Fin (d + 1))),
          (fun ζ => (⟪ζ, e⟫ : ℝ) ^ 2 * g ζ) ↑ξ⟫ ∂μ)
      = ∫ ξ, ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * (g ↑ξ * Δ (homExt g) ↑ξ) ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [RCLike.inner_apply, conj_trivial]; ring
  calc ∫ ξ, gradNormSq (homExt fun ζ => ⟪ζ, e⟫ * g ζ) ξ ∂μ
      = ∫ ξ, (gradInner (homExt g) (homExt fun ζ => (⟪ζ, e⟫ : ℝ) ^ 2 * g ζ) ↑ξ
          + (1 - ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2) * g ↑ξ ^ 2) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall hpt)
    _ = (∫ ξ, gradInner (homExt g) (homExt fun ζ => (⟪ζ, e⟫ : ℝ) ^ 2 * g ζ) ↑ξ ∂μ)
          + ∫ ξ, (1 - ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2) * g ↑ξ ^ 2 ∂μ :=
        integral_add hIA hIB
    _ = (-∫ ξ, ⟪Δ (homExt g) (↑ξ : EuclideanSpace ℝ (Fin (d + 1))),
            (fun ζ => (⟪ζ, e⟫ : ℝ) ^ 2 * g ζ) ↑ξ⟫ ∂μ)
          + ∫ ξ, (1 - ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2) * g ↑ξ ^ 2 ∂μ := by
        rw [hGreen]
    _ = -(∫ ξ, ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * (g ↑ξ * Δ (homExt g) ↑ξ) ∂μ)
          + ∫ ξ, (1 - ⟪(↑ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2) * g ↑ξ ^ 2 ∂μ := by
        rw [hfirst]

end HarmonicMap
