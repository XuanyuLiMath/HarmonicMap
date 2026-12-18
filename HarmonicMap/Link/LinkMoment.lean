module

public import HarmonicMap.Link.Residual
public import HarmonicMap.Link.Conformal
public import HarmonicMap.Sphere.QuadraticMoment

/-!
# The moment in the least singular direction: `lem:moment`

`main.tex` lines 553–661 for a smooth link, before division by `c = 1 - |ū|²`. The harmonic
equation is not used. `x = ⟨ξ, e⟩` for a unit vector `e`, `v = A ξ`, `w = linkResidual u`.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

section General

variable {d k : ℕ} {u : EuclideanSpace ℝ (Fin (d + 1)) → EuclideanSpace ℝ (Fin (k + 1))}

/-- The derivative on the sphere of the degree-0 extension of a linear coordinate:
`D(homExt ⟨·, c⟩)(ξ) v = ⟨v, c⟩ - ⟨ξ, v⟩ ⟨ξ, c⟩`, the tangential projection off the radial
direction. -/
private theorem fderiv_homExt_inner (c : EuclideanSpace ℝ (Fin (d + 1)))
    {ξ : EuclideanSpace ℝ (Fin (d + 1))}
    (hξ : ξ ∈ sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    fderiv ℝ (homExt (fun x => (⟪x, c⟫ : ℝ))) ξ v = ⟪v, c⟫ - ⟪ξ, v⟫ * ⟪ξ, c⟫ := by
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by intro h; rw [h, norm_zero] at hξ1; exact zero_ne_one hξ1
  have hξn : ‖ξ‖ ≠ 0 := by rw [hξ1]; exact one_ne_zero
  have hξsq : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hξn
  have hfun : (homExt (fun x => (⟪x, c⟫ : ℝ))) = fun y => ‖y‖⁻¹ * (⟪y, c⟫ : ℝ) := by
    funext x; simp only [homExt]; rw [real_inner_smul_left]
  have hP : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) => (⟪y, c⟫ : ℝ))
      (innerSL ℝ c) ξ := by
    have hfe : (fun y : EuclideanSpace ℝ (Fin (d + 1)) => (⟪y, c⟫ : ℝ)) = ⇑(innerSL ℝ c) := by
      funext y; rw [innerSL_apply_apply]; exact real_inner_comm c y
    rw [hfe]; exact (innerSL ℝ c).hasFDerivAt
  have hNorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖y‖)
      ((1 / (2 * Real.sqrt (‖ξ‖ ^ 2))) • (2 • innerSL ℝ ξ)) ξ := by
    have e1 : (fun y : EuclideanSpace ℝ (Fin (d + 1)) => ‖y‖)
        = fun y => Real.sqrt (‖y‖ ^ 2) := by
      funext y; rw [Real.sqrt_sq (norm_nonneg y)]
    rw [e1]; exact (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.sqrt hξsq
  have hN : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin (d + 1)) => (‖y‖)⁻¹)
      ((-(‖ξ‖ ^ 2)⁻¹) • ((1 / (2 * Real.sqrt (‖ξ‖ ^ 2))) • (2 • innerSL ℝ ξ))) ξ :=
    (hasDerivAt_inv hξn).comp_hasFDerivAt ξ hNorm
  have hmul : HasFDerivAt (homExt (fun x => (⟪x, c⟫ : ℝ)))
      ((‖ξ‖)⁻¹ • innerSL ℝ c + (⟪ξ, c⟫ : ℝ) • ((-(‖ξ‖ ^ 2)⁻¹)
          • ((1 / (2 * Real.sqrt (‖ξ‖ ^ 2))) • (2 • innerSL ℝ ξ)))) ξ := by
    rw [hfun]; exact hN.mul hP
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, innerSL_apply_apply,
    smul_eq_mul, hξ1, one_pow, Real.sqrt_one, inv_one, mul_one, one_mul, nsmul_eq_mul,
    Nat.cast_ofNat]
  rw [real_inner_comm c v]
  ring

/-- Weighted integration by parts on the sphere for a scalar `g` on `S^d`:
`∫ D(homExt g)(ξ) e · ⟨ξ, c⟩ = (d + 1) ∫ ⟨ξ, e⟩ ⟨ξ, c⟩ g - ⟨e, c⟩ ∫ g`, obtained from the
unweighted first-moment identity applied to the product `g ⟨·, c⟩` and the Leibniz rule. -/
private theorem sphere_integral_fderiv_homExt_mul_inner
    {g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))))
    (e c : EuclideanSpace ℝ (Fin (d + 1))) :
    ∫ ξ, fderiv ℝ (homExt g) (ξ : EuclideanSpace ℝ (Fin (d + 1))) e
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ((d : ℝ) + 1) * (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * g ξ
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - ⟪e, c⟫ * ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hLc : ContDiffOn ℝ ∞ (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, c⟫ : ℝ)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) :=
    contDiffOn_homExt_of_contDiffOn (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have hG : ContDiffOn ℝ ∞ (homExt (fun ζ => g ζ * ⟪ζ, c⟫))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := hg.mul hLc
  have cg : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => g ξ) :=
    continuous_sphere_restrict hg.continuousOn
  have ce : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have cc : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have cfg : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      fderiv ℝ (homExt g) (ξ : EuclideanSpace ℝ (Fin (d + 1))) e) :=
    (contDiffOn_conformalField hg e).continuousOn.comp_continuous continuous_subtype_val
      (fun ξ => ne_zero_of_mem_unit_sphere ξ)
  have hI1 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * fderiv ℝ (homExt g) ξ e)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (cc.mul cfg)
  have hI2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      g ξ * ⟪e, c⟫) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (cg.mul continuous_const)
  have hI3 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      g ξ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
        * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (cg.mul (ce.mul cc))
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      fderiv ℝ (homExt (fun ζ => g ζ * ⟪ζ, c⟫)) (ξ : EuclideanSpace ℝ (Fin (d + 1))) e
        = ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * fderiv ℝ (homExt g) ξ e
          + (g ξ * ⟪e, c⟫ - g ξ
            * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
              * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫)) := fun ξ => by
    have hξ1 : ‖(ξ : EuclideanSpace ℝ (Fin (d + 1)))‖ = 1 := mem_sphere_zero_iff_norm.mp ξ.2
    have hξ0 : (ξ : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := ne_zero_of_mem_unit_sphere ξ
    have hξmem : (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := by simpa using hξ0
    have hdg : DifferentiableAt ℝ (homExt g) (ξ : EuclideanSpace ℝ (Fin (d + 1))) :=
      (hg.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hξmem)
    have hdLc : DifferentiableAt ℝ
        (homExt (fun x : EuclideanSpace ℝ (Fin (d + 1)) => (⟪x, c⟫ : ℝ)))
        (ξ : EuclideanSpace ℝ (Fin (d + 1))) :=
      (hLc.differentiableOn (by simp)).differentiableAt (isOpen_compl_singleton.mem_nhds hξmem)
    have hhom : ∀ (h : EuclideanSpace ℝ (Fin (d + 1)) → ℝ),
        homExt h (ξ : EuclideanSpace ℝ (Fin (d + 1))) = h ξ := fun h => by
      simp only [homExt]; rw [hξ1, inv_one, one_smul]
    rw [show (homExt (fun ζ => g ζ * ⟪ζ, c⟫))
          = fun x => homExt g x * homExt (fun ζ => (⟪ζ, c⟫ : ℝ)) x from rfl,
      fderiv_fun_mul hdg hdLc]
    simp only [add_apply, smul_apply, smul_eq_mul, hhom]
    rw [fderiv_homExt_inner c ξ.2 e]
    ring
  have hI23 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      g ξ * ⟪e, c⟫ - g ξ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
        * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ ((cg.mul continuous_const).sub (cg.mul (ce.mul cc)))
  have hsplit : (∫ ξ, fderiv ℝ (homExt (fun ζ => g ζ * ⟪ζ, c⟫))
        (ξ : EuclideanSpace ℝ (Fin (d + 1))) e
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * fderiv ℝ (homExt g) ξ e
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        + ((∫ ξ, g ξ * ⟪e, c⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
          - ∫ ξ, g ξ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
              * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫)
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) :=
    calc ∫ ξ, fderiv ℝ (homExt (fun ζ => g ζ * ⟪ζ, c⟫))
            (ξ : EuclideanSpace ℝ (Fin (d + 1))) e
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
        = ∫ ξ, (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * fderiv ℝ (homExt g) ξ e
            + (g ξ * ⟪e, c⟫ - g ξ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
                * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫)))
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
          integral_congr_ae (Filter.Eventually.of_forall hpt)
      _ = (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * fderiv ℝ (homExt g) ξ e
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
          + ∫ ξ, (g ξ * ⟪e, c⟫ - g ξ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
              * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫))
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := integral_add hI1 hI23
      _ = (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * fderiv ℝ (homExt g) ξ e
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
          + ((∫ ξ, g ξ * ⟪e, c⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
            - ∫ ξ, g ξ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
                * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫)
                ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
          rw [integral_sub hI2 hI3]
  have happly : (∫ ξ, fderiv ℝ (homExt (fun ζ => g ζ * ⟪ζ, c⟫))
        (ξ : EuclideanSpace ℝ (Fin (d + 1))) e
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (d : ℝ) * ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * g ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [sphere_integral_fderiv_homExt_apply hG e]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    change ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
        * (g ξ * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫)
        = ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * g ξ
    ring
  have hA : (∫ ξ, fderiv ℝ (homExt g) (ξ : EuclideanSpace ℝ (Fin (d + 1))) e
        * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * fderiv ℝ (homExt g) ξ e
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_); ring
  have hB : (∫ ξ, g ξ * ⟪e, c⟫ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ⟪e, c⟫ * ∫ ξ, g ξ ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    rw [integral_mul_const]; ring
  have hC : (∫ ξ, g ξ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
        * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫)
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * g ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_); ring
  rw [hsplit, hB, hC] at happly
  rw [hA]
  linear_combination happly

/-- The first moments of a conformal derivative (`Π₁ Z_1 = 6 Π₁(x Π₂ p)`, `main.tex` line 599):
`∫ ⟨b, Z_e⟩ ξ = (d + 1) ∫ x (b · w) ξ`. -/
theorem integral_inner_conformalField_smul (hu : IsSmoothLink d k u)
    (e : EuclideanSpace ℝ (Fin (d + 1))) (b : EuclideanSpace ℝ (Fin (k + 1))) :
    ∫ ξ, ⟪b, conformalField u e ξ⟫ • (ξ : EuclideanSpace ℝ (Fin (d + 1)))
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ((d : ℝ) + 1) • quadraticMoment u e b := by
  have hd1 : ((d : ℝ) + 1) ≠ 0 := by positivity
  have hUcont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      u (ξ : EuclideanSpace ℝ (Fin (d + 1)))) :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have hbucont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪b, u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ)) := continuous_const.inner hUcont
  have hwcont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ)) :=
    continuous_const.inner ((hUcont.sub continuous_const).sub
      ((firstHarmonic u).continuous.comp continuous_subtype_val))
  have hAcont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ)) :=
    continuous_const.inner ((firstHarmonic u).continuous.comp continuous_subtype_val)
  have hbZcont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪b, conformalField u e (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ)) :=
    continuous_const.inner (continuous_sphere_restrict
      (conformalField_isLinkVariation hu e).1.continuousOn)
  have hecont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have hg : ContDiffOn ℝ ∞ (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ)))
      ({0}ᶜ : Set (EuclideanSpace ℝ (Fin (d + 1)))) := contDiffOn_const.inner ℝ hu.contDiffOn
  -- `⟨b, Z_e⟩` on the sphere is the directional derivative of the component `⟨b, u⟩`.
  have hbZ : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      (⟪b, conformalField u e (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ)
        = fderiv ℝ (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) (ξ : EuclideanSpace ℝ (Fin (d + 1))) e :=
    fun ξ => by
      have hξ0 : (ξ : EuclideanSpace ℝ (Fin (d + 1))) ≠ 0 := ne_zero_of_mem_unit_sphere ξ
      have hU : DifferentiableAt ℝ (homExt u) (ξ : EuclideanSpace ℝ (Fin (d + 1))) :=
        (hu.contDiffOn.differentiableOn (by simp)).differentiableAt
          (isOpen_compl_singleton.mem_nhds (by simpa using hξ0))
      rw [show (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) = fun x => (⟪b, homExt u x⟫ : ℝ) from rfl,
        fderiv_inner_apply (𝕜 := ℝ) (differentiableAt_const b) hU e]
      simp [conformalField]
  refine ext_inner_left ℝ fun c => ?_
  have hcomm : ∀ y : EuclideanSpace ℝ (Fin (d + 1)), (⟪c, y⟫ : ℝ) = ⟪y, c⟫ :=
    fun y => (real_inner_comm c y).symm
  have hccont : Continuous (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ : ℝ)) :=
    continuous_subtype_val.inner continuous_const
  have hLHSint : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪b, conformalField u e (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ)
        • (ξ : EuclideanSpace ℝ (Fin (d + 1))))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ (hbZcont.smul continuous_subtype_val)
  have hQint : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
        * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        • (ξ : EuclideanSpace ℝ (Fin (d + 1))))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    integrable_sphere_of_continuous d _ ((hecont.mul hwcont).smul continuous_subtype_val)
  -- Pull the inner product `⟨c, ·⟩` through both vector integrals.
  rw [real_inner_smul_right,
    show quadraticMoment u e b
      = ∫ ξ, (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
          * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
          • (ξ : EuclideanSpace ℝ (Fin (d + 1)))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) from rfl,
    ← integral_inner hQint, ← integral_inner hLHSint]
  simp only [real_inner_smul_right]
  simp only [hcomm]
  -- The scalar first moment of `⟨b, Z_e⟩`, via weighted integration by parts.
  have hL : (∫ ξ, (⟪b, conformalField u e (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ)
        * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ((d : ℝ) + 1) * (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * ⟪b, u ξ⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - ⟪e, c⟫ * ⟪b, sphereAverage u⟫ := by
    have hbZmul : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (⟪b, conformalField u e (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ)
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫
          = fderiv ℝ (homExt (fun ζ => (⟪b, u ζ⟫ : ℝ))) (ξ : EuclideanSpace ℝ (Fin (d + 1))) e
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ := fun ξ => by rw [hbZ ξ]
    have hPbeta : (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * (fun ζ => (⟪b, u ζ⟫ : ℝ)) ξ
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * ⟪b, u ξ⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := rfl
    rw [integral_congr_ae (Filter.Eventually.of_forall hbZmul),
      sphere_integral_fderiv_homExt_mul_inner hg e c, hPbeta,
      show (∫ ξ, (fun ζ => (⟪b, u ζ⟫ : ℝ)) (ξ : EuclideanSpace ℝ (Fin (d + 1)))
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = ⟪b, sphereAverage u⟫
        from sphereAverage_inner hu.contDiffOn b]
  -- The scalar second moment of `x (b · w)` collapses by orthogonality to degrees `0` and `1`.
  have hR : (∫ ξ, (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
        * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * ⟪b, u ξ⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - ⟪b, sphereAverage u⟫ * (⟪e, c⟫ / ((d : ℝ) + 1)) := by
    have IX : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * ⟪b, u ξ⟫)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ ((hecont.mul hccont).mul hbucont)
    have Imid : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪b, sphereAverage u⟫ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫))
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ (continuous_const.mul (hecont.mul hccont))
    have Iodd : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫
          * ⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _ ((hecont.mul hccont).mul hAcont)
    have hexp : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
          * ⟪b, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫)
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫
          = ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
              * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * ⟪b, u ξ⟫
            - ⟪b, sphereAverage u⟫ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
                * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫)
            - ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
                * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫
                * ⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ := fun ξ => by
      simp only [linkResidual, inner_sub_right]; ring
    have hAmB : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫ * ⟪b, u ξ⟫
          - ⟪b, sphereAverage u⟫ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
              * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫))
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
      integrable_sphere_of_continuous d _
        (((hecont.mul hccont).mul hbucont).sub (continuous_const.mul (hecont.mul hccont)))
    rw [integral_congr_ae (Filter.Eventually.of_forall hexp),
      integral_sub hAmB Iodd, integral_sub IX Imid,
      show (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫
            * ⟪b, firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) = 0 from
        sphere_integral_eq_zero_of_odd
          (f := fun x => ⟪x, e⟫ * ⟪x, c⟫ * ⟪b, firstHarmonic u x⟫)
          (fun x => by simp only [inner_neg_left, inner_neg_right, map_neg]; ring),
      show (∫ ξ, ⟪b, sphereAverage u⟫ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), c⟫)
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
          = ⟪b, sphereAverage u⟫ * (⟪e, c⟫ / ((d : ℝ) + 1)) from by
        rw [integral_const_mul, sphere_inner_moment]]
    ring
  rw [hL, hR]
  field_simp

/-- **The first claim of `lem:moment`** (`36 y ≤ a_1`, `main.tex` lines 565 and 599–600), in every
dimension: `(d + 1)³ ∑ |∫ x (b_i · w) ξ|² ≤ ∫ |Z_e|²`. -/
theorem sum_normSq_quadraticMoment_le {ι : Type*} [Fintype ι] (hu : IsSmoothLink d k u)
    (e : EuclideanSpace ℝ (Fin (d + 1)))
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    ((d : ℝ) + 1) ^ 3 * ∑ i, ‖quadraticMoment u e (b i)‖ ^ 2
      ≤ ∫ ξ, ‖conformalField u e ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := by
  have hZ : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      conformalField u e ξ :=
    continuous_sphere_restrict (conformalField_isLinkVariation hu e).1.continuousOn
  have hc : ∀ i, Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪b i, conformalField u e ξ⟫ := fun i => (continuous_const (y := b i)).inner hZ
  have h1 : ∀ i, ((d : ℝ) + 1) ^ 3 * ‖quadraticMoment u e (b i)‖ ^ 2
      ≤ ∫ ξ, ⟪b i, conformalField u e ξ⟫ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun i => by
    have h2 := sphere_bessel_one (hc i)
    rw [integral_inner_conformalField_smul hu e (b i), norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs] at h2
    linarith
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  have J : ∀ i, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪b i, conformalField u e ξ⟫ ^ 2) (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun i => integrable_sphere_of_continuous d _ ((hc i).pow 2)
  rw [← integral_finsetSum _ fun i _ => J i]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only
  rw [← b.sum_sq_norm_inner_right (conformalField u e ξ)]
  simp only [Real.norm_eq_abs, sq_abs]

/-- Additivity of the integral for six summands, in the grouping used below. -/
theorem integral_add_six {α : Type*} [MeasurableSpace α] {μ : Measure α} {f₁ f₂ f₃ f₄ f₅ f₆ : α → ℝ}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ) (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ)
    (h₅ : Integrable f₅ μ) (h₆ : Integrable f₆ μ) :
    ∫ a, (f₁ a + f₂ a + (f₃ a + f₄ a + (f₅ a + f₆ a))) ∂μ
      = (∫ a, f₁ a ∂μ) + (∫ a, f₂ a ∂μ) + ((∫ a, f₃ a ∂μ) + (∫ a, f₄ a ∂μ)
        + ((∫ a, f₅ a ∂μ) + ∫ a, f₆ a ∂μ)) := by
  rw [integral_add (f := fun a => f₁ a + f₂ a) (g := fun a => f₃ a + f₄ a + (f₅ a + f₆ a))
      (h₁.add h₂) ((h₃.add h₄).add (h₅.add h₆)), integral_add h₁ h₂,
    integral_add (f := fun a => f₃ a + f₄ a) (g := fun a => f₅ a + f₆ a) (h₃.add h₄) (h₅.add h₆),
    integral_add h₃ h₄, integral_add h₅ h₆]

/-- **The expansion of `∫ x² |u|² = 1 / (d + 1)`** (`main.tex` lines 650–658), in every
dimension: `2 c + (d + 1) ∫ |w|² - 2 |A e|² = (d + 1) (d + 3) ∫ x² (|w|² + 2 ū · w + 2 v · w)`. -/
theorem moment_master_identity (hu : IsSmoothLink d k u) {e : EuclideanSpace ℝ (Fin (d + 1))}
    (he : ‖e‖ = 1) :
    2 * (1 - ‖sphereAverage u‖ ^ 2)
        + ((d : ℝ) + 1) * (∫ ξ, ‖linkResidual u ξ‖ ^ 2
            ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
        - 2 * ‖firstHarmonic u e‖ ^ 2
      = ((d : ℝ) + 1) * ((d : ℝ) + 3)
          * ((∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ‖linkResidual u ξ‖ ^ 2
                ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
            + 2 * (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
                * ⟪sphereAverage u, linkResidual u ξ⟫
                ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
            + 2 * ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
                * ⟪firstHarmonic u ξ, linkResidual u ξ⟫
                ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) := by
  have hu' := hu.contDiffOn
  have hc : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => u ξ :=
    continuous_sphere_restrict hu'.continuousOn
  have hL : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      firstHarmonic u ξ := (firstHarmonic u).continuous.comp continuous_subtype_val
  have hw : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 => linkResidual u ξ :=
    (hc.sub continuous_const).sub hL
  have hx : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ := continuous_subtype_val.inner continuous_const
  have I : ∀ f : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 → ℝ, Continuous f →
      Integrable f (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun f hf =>
    integrable_sphere_of_continuous d f hf
  have hd : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  obtain ⟨m, hm⟩ : ∃ m, m = sphereAverage u := ⟨_, rfl⟩
  obtain ⟨L, hLd⟩ : ∃ L, L = firstHarmonic u := ⟨_, rfl⟩
  -- second moment of `x`
  have e1 : ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 1 / ((d : ℝ) + 1) := by
    have := sphere_inner_moment d e e
    rw [real_inner_self_eq_norm_sq, he, one_pow] at this
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    ring
  -- fourth moments
  have e2 : ((d : ℝ) + 1) * ((d : ℝ) + 3) * ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
        * ‖firstHarmonic u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ((d : ℝ) + 1) * (∫ ξ, ‖firstHarmonic u ξ‖ ^ 2
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))) + 2 * ‖firstHarmonic u e‖ ^ 2 := by
    obtain ⟨b, hb⟩ : ∃ b : OrthonormalBasis (Fin (k + 1)) ℝ (EuclideanSpace ℝ (Fin (k + 1))),
      b = EuclideanSpace.basisFun (Fin (k + 1)) ℝ := ⟨_, rfl⟩
    have h1 : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ‖firstHarmonic u ξ‖ ^ 2
          = ∑ i, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
            * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))),
                ContinuousLinearMap.adjoint (firstHarmonic u) (b i)⟫ ^ 2 := by
      intro ξ
      rw [← b.sum_sq_norm_inner_left (firstHarmonic u ξ), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [ContinuousLinearMap.adjoint_inner_right, Real.norm_eq_abs, sq_abs]
    simp only [h1]
    have J : ∀ i, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
        ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
          * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))),
              ContinuousLinearMap.adjoint (firstHarmonic u) (b i)⟫ ^ 2)
        (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun i =>
      I _ ((hx.pow 2).mul ((continuous_subtype_val.inner continuous_const).pow 2))
    rw [integral_finsetSum _ fun i _ => J i, Finset.mul_sum]
    simp only [sphere_inner_sq_mul_inner_sq he]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum,
      sum_normSq_adjoint_eq_sphere_integral (firstHarmonic u) b,
      ← b.sum_sq_norm_inner_left (firstHarmonic u e)]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm, ContinuousLinearMap.adjoint_inner_right, Real.norm_eq_abs, sq_abs]
  -- the odd term
  have e3 : ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
      * ⟪sphereAverage u, firstHarmonic u ξ⟫
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = 0 := by
    refine sphere_integral_eq_zero_of_odd (d := d)
      (f := fun x => ⟪x, e⟫ ^ 2 * ⟪sphereAverage u, firstHarmonic u x⟫) fun x => ?_
    rw [inner_neg_left, map_neg, inner_neg_right]
    ring
  have hpy := sphere_pythagoras d u hu'
  rw [sphere_integral_normSq_one d k u hu] at hpy
  have hW : ∫ ξ, ‖u ξ - sphereAverage u - firstHarmonic u ξ‖ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := rfl
  rw [hW] at hpy
  -- expansion of `x² |u|²`
  have hexp : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
        = (‖sphereAverage u‖ ^ 2 * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
            + ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ‖firstHarmonic u ξ‖ ^ 2)
          + ((⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ‖linkResidual u ξ‖ ^ 2
            + 2 * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
                * ⟪sphereAverage u, firstHarmonic u ξ⟫))
          + (2 * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
                * ⟪sphereAverage u, linkResidual u ξ⟫)
            + 2 * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
                * ⟪firstHarmonic u ξ, linkResidual u ξ⟫))) := by
    intro ξ
    have h1 : u ξ = sphereAverage u + firstHarmonic u ξ + linkResidual u ξ := by
      rw [linkResidual]
      abel
    have h2 : ‖u ξ‖ ^ 2 = 1 := by
      rw [mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2), one_pow]
    rw [h1, norm_add_sq_real, norm_add_sq_real, inner_add_left] at h2
    linear_combination (-⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2) * h2
  have J1 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ‖sphereAverage u‖ ^ 2 * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := I _ (continuous_const.mul (hx.pow 2))
  have J2 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ‖firstHarmonic u ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := I _ ((hx.pow 2).mul (hL.norm.pow 2))
  have J3 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ‖linkResidual u ξ‖ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := I _ ((hx.pow 2).mul (hw.norm.pow 2))
  have J4 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      2 * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
        * ⟪sphereAverage u, firstHarmonic u ξ⟫))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    I _ (continuous_const.mul ((hx.pow 2).mul (continuous_const.inner hL)))
  have J5 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      2 * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
        * ⟪sphereAverage u, linkResidual u ξ⟫))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    I _ (continuous_const.mul ((hx.pow 2).mul (continuous_const.inner hw)))
  have J6 : Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      2 * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
        * ⟪firstHarmonic u ξ, linkResidual u ξ⟫))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    I _ (continuous_const.mul ((hx.pow 2).mul (hL.inner hw)))
  have hint : ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
      ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) = _ :=
    integral_congr_ae (Filter.Eventually.of_forall hexp)
  rw [integral_add_six J1 J2 J3 J4 J5 J6, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, e1, e3] at hint
  have h3 : ((d : ℝ) + 1) * ((d : ℝ) + 3) * (1 / ((d : ℝ) + 1)) = (d : ℝ) + 3 := by
    field_simp
  linear_combination (((d : ℝ) + 1) * ((d : ℝ) + 3)) * hint + e2 - ((d : ℝ) + 1) * hpy
    - (1 - ‖sphereAverage u‖ ^ 2) * h3

/-- Only the degree-two part couples with the mean (`main.tex` lines 614–615):
`|∫ x² m · w| ≤ |m| (∑ |∫ x (b_i · w) ξ|²)^{1/2}` for a unit vector `e`. -/
theorem abs_mean_coupling_le {ι : Type*} [Fintype ι] (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {e : EuclideanSpace ℝ (Fin (d + 1))} (he : ‖e‖ = 1) (m : EuclideanSpace ℝ (Fin (k + 1)))
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (k + 1)))) :
    |∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ⟪m, linkResidual u ξ⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))|
      ≤ ‖m‖ * √(∑ i, ‖quadraticMoment u e (b i)‖ ^ 2) := by
  -- Continuity of the coordinate `x = ⟨ξ, e⟩` and of the components `b_i · w` on the sphere.
  have hx : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hwi : ∀ i, Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪b i, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ) :=
    fun i => continuous_sphere_restrict (contDiffOn_homExt_inner_linkResidual hu (b i)).continuousOn
  -- The integrand of `quadraticMoment u e (b i)` is integrable (continuous on the compact sphere).
  have hQint : ∀ i, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ * ⟪b i, linkResidual u ξ⟫)
        • (ξ : EuclideanSpace ℝ (Fin (d + 1))))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun i => integrable_sphere_of_continuous d _ ((hx.mul (hwi i)).smul continuous_subtype_val)
  -- `⟨e, Q_i⟩ = ∫ x² (b_i · w)`: pull the inner product `⟨e, ·⟩` through the vector integral.
  have hQe : ∀ i, ⟪e, quadraticMoment u e (b i)⟫
      = ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ⟪b i, linkResidual u ξ⟫
          ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) := fun i => by
    rw [show quadraticMoment u e (b i)
          = ∫ ξ, (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ * ⟪b i, linkResidual u ξ⟫)
              • (ξ : EuclideanSpace ℝ (Fin (d + 1)))
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) from rfl,
      ← integral_inner (hQint i) e]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    dsimp only
    rw [real_inner_smul_right, real_inner_comm e (ξ : EuclideanSpace ℝ (Fin (d + 1)))]
    ring
  -- Expand `⟨m, w⟩ = ∑ i, ⟨m, b_i⟩ (b_i · w)` over the target basis, pointwise.
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ⟪m, linkResidual u ξ⟫
        = ∑ i, ⟪m, b i⟫ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
            * ⟪b i, linkResidual u ξ⟫) := fun ξ => by
    rw [← b.sum_inner_mul_inner m (linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hintg : ∀ i, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      ⟪m, b i⟫ * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ⟪b i, linkResidual u ξ⟫))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun i => integrable_sphere_of_continuous d _ (continuous_const.mul ((hx.pow 2).mul (hwi i)))
  -- `∫ x² (m · w) = ∑ i, ⟨m, b_i⟩ ⟨e, Q_i⟩`.
  have key : (∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ⟪m, linkResidual u ξ⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))))
      = ∑ i, ⟪m, b i⟫ * ⟪e, quadraticMoment u e (b i)⟫ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_finsetSum _ fun i _ => hintg i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, ← hQe i]
  rw [key]
  -- Discrete Cauchy–Schwarz, Parseval `∑ ⟨m, b_i⟩² = ‖m‖²`, and `⟨e, Q_i⟩² ≤ ‖Q_i‖²`.
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => (⟪m, b i⟫ : ℝ)) (fun i => (⟪e, quadraticMoment u e (b i)⟫ : ℝ))
  have hpar : ∑ i, (⟪m, b i⟫ : ℝ) ^ 2 = ‖m‖ ^ 2 := b.sum_sq_inner_left m
  have hdle : ∑ i, (⟪e, quadraticMoment u e (b i)⟫ : ℝ) ^ 2
      ≤ ∑ i, ‖quadraticMoment u e (b i)‖ ^ 2 := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hb : |⟪e, quadraticMoment u e (b i)⟫| ≤ ‖quadraticMoment u e (b i)‖ := by
      have h := abs_real_inner_le_norm e (quadraticMoment u e (b i))
      rwa [he, one_mul] at h
    calc (⟪e, quadraticMoment u e (b i)⟫ : ℝ) ^ 2
        = |⟪e, quadraticMoment u e (b i)⟫| ^ 2 := (sq_abs _).symm
      _ ≤ ‖quadraticMoment u e (b i)‖ ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hb 2
  calc |∑ i, ⟪m, b i⟫ * ⟪e, quadraticMoment u e (b i)⟫|
      = √((∑ i, ⟪m, b i⟫ * ⟪e, quadraticMoment u e (b i)⟫) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ √((∑ i, (⟪m, b i⟫ : ℝ) ^ 2) * ∑ i, (⟪e, quadraticMoment u e (b i)⟫ : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt hcs
    _ = √(∑ i, (⟪m, b i⟫ : ℝ) ^ 2) * √(∑ i, (⟪e, quadraticMoment u e (b i)⟫ : ℝ) ^ 2) :=
        Real.sqrt_mul (Finset.sum_nonneg fun i _ => sq_nonneg _) _
    _ = ‖m‖ * √(∑ i, (⟪e, quadraticMoment u e (b i)⟫ : ℝ) ^ 2) := by
        rw [hpar, Real.sqrt_sq (norm_nonneg m)]
    _ ≤ ‖m‖ * √(∑ i, ‖quadraticMoment u e (b i)‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdle) (norm_nonneg m)

/-- The mixed term in diagonal frames (`main.tex` lines 636–646): if `Aᵗ b_i = s_i a_i`, then
`∫ x² v · w = ∑ s_i ∫ x² ⟨ξ, a_i⟩ (b_i · w)`. -/
theorem mixed_coupling_eq {ι : Type*} [Fintype ι] (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (e : EuclideanSpace ℝ (Fin (d + 1)))
    (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ (Fin (k + 1))))
    {a : ι → EuclideanSpace ℝ (Fin (d + 1))} {s : ι → ℝ}
    (hA : ∀ i, ContinuousLinearMap.adjoint (firstHarmonic u) (b i) = s i • a i) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ⟪firstHarmonic u ξ, linkResidual u ξ⟫
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin (d + 1))))
      = ∑ i, s i * cubicMoment u e (a i) (b i) := by
  -- Continuity of the coordinates `x = ⟨ξ, e⟩`, `⟨ξ, a i⟩` and of the components `b_i · w`.
  have hx : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have hxa : ∀ i, Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a i⟫ : ℝ) :=
    fun _ => continuous_subtype_val.inner continuous_const
  have hwi : ∀ i, Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      (⟪b i, linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))⟫ : ℝ) :=
    fun i => continuous_sphere_restrict (contDiffOn_homExt_inner_linkResidual hu (b i)).continuousOn
  -- Each summand of `s i (x² ⟨ξ, a i⟩ (b_i · w))` is integrable (continuous on the compact sphere).
  have hintg : ∀ i, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 =>
      s i * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
        * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a i⟫ * ⟪b i, linkResidual u ξ⟫)))
      (sphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))) :=
    fun i => integrable_sphere_of_continuous d _
      (continuous_const.mul ((hx.pow 2).mul ((hxa i).mul (hwi i))))
  -- Expand `⟨v, w⟩ = ∑ i ⟨v, b_i⟩ (b_i · w)` and use `⟨v, b_i⟩ = ⟨A ξ, b_i⟩ = s i ⟨ξ, a i⟩`.
  have hpt : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1,
      ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2 * ⟪firstHarmonic u ξ, linkResidual u ξ⟫
        = ∑ i, s i * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), e⟫ ^ 2
            * (⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a i⟫ * ⟪b i, linkResidual u ξ⟫)) := by
    intro ξ
    rw [← b.sum_inner_mul_inner (firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1))))
          (linkResidual u (ξ : EuclideanSpace ℝ (Fin (d + 1)))), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hcoef : (⟪firstHarmonic u (ξ : EuclideanSpace ℝ (Fin (d + 1))), b i⟫ : ℝ)
        = s i * ⟪(ξ : EuclideanSpace ℝ (Fin (d + 1))), a i⟫ := by
      rw [← ContinuousLinearMap.adjoint_inner_right (firstHarmonic u)
            (ξ : EuclideanSpace ℝ (Fin (d + 1))) (b i), hA i, real_inner_smul_right]
    rw [hcoef]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_finsetSum _ fun i _ => hintg i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  rfl

end General

section Five

variable {u : EuclideanSpace ℝ (Fin 6) → EuclideanSpace ℝ (Fin 6)}

/-- The quadratic moment of `w` on `S⁵` (`main.tex` lines 616–634), summed over a target basis. -/
theorem integral_sq_mul_normSq_linkResidual_le (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {e : EuclideanSpace ℝ (Fin 6)} (he : ‖e‖ = 1)
    (b : OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6))) :
    ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2 * ‖linkResidual u ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))
      ≤ 23 / 200 * (∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
        + 89 / 50 * (6 * ∑ i, ‖quadraticMoment u e (b i)‖ ^ 2)
        + 1 / 10 * ∑ i, residualExcess u (b i) := by
  have hs := fun i => contDiffOn_homExt_inner_linkResidual (d := 5) (k := 5) hu (b i)
  have hc : ∀ i, Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 =>
      ⟪b i, linkResidual u ξ⟫ := fun i => continuous_sphere_restrict (hs i).continuousOn
  have hx : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 =>
      ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ := continuous_subtype_val.inner continuous_const
  -- one component
  have h1 : ∀ i, ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2 * ⟪b i, linkResidual u ξ⟫ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))
      ≤ 23 / 200 * residualMass u (b i) + 89 / 50 * (6 * ‖quadraticMoment u e (b i)‖ ^ 2)
        + 1 / 10 * residualExcess u (b i) := fun i => by
    obtain ⟨m0, m1⟩ := inner_linkResidual_moments (d := 5) (k := 5) hu (b i)
    have h := sphere_quadratic_moment_le he (hs i) m0 m1
    have h6 : 2 * ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 6)) : ℕ) : ℝ) = 12 := by
      rw [finrank_euclideanSpace_fin]
      norm_num
    rw [residualExcess, residualMass, quadraticMoment, h6]
    exact h
  -- summation
  have J : ∀ i, Integrable (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin 6)) 1 =>
      ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2 * ⟪b i, linkResidual u ξ⟫ ^ 2)
      (sphereMeasure (EuclideanSpace ℝ (Fin 6))) := fun i =>
    integrable_sphere_of_continuous 5 _ ((hx.pow 2).mul ((hc i).pow 2))
  have h2 : ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2 * ‖linkResidual u ξ‖ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6)))
      = ∑ i, ∫ ξ, ⟪(ξ : EuclideanSpace ℝ (Fin 6)), e⟫ ^ 2 * ⟪b i, linkResidual u ξ⟫ ^ 2
        ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))) := by
    rw [← integral_finsetSum _ fun i _ => J i]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only
    rw [← b.sum_sq_norm_inner_right (linkResidual u ξ), Finset.mul_sum]
    simp only [Real.norm_eq_abs, sq_abs]
  rw [h2, ← sum_residualMass (d := 5) (k := 5) hu b]
  refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum]

/-- The cubic coupling in the direction `e` itself (`main.tex` lines 639–647):
`9 · 128 (∫ x³ (b · w))² ≤ excess`. -/
theorem cubicMoment_self_sq_le (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {e : EuclideanSpace ℝ (Fin 6)} (he : ‖e‖ = 1) (b : EuclideanSpace ℝ (Fin 6)) :
    9 * 128 * cubicMoment u e e b ^ 2 ≤ residualExcess u b := by
  obtain ⟨h0, h1⟩ := inner_linkResidual_moments (d := 5) (k := 5) hu b
  have hs := contDiffOn_homExt_inner_linkResidual (d := 5) (k := 5) hu b
  have h2 := sphere_cubic_moment_sq_le he hs h1 e
  have h3 := (cubicComponent_le hs h0 h1).1
  rw [he] at h2
  rw [residualExcess, residualMass, cubicMoment, finrank_euclideanSpace_fin]
  push_cast
  linarith

/-- The cubic coupling in a direction `a ⊥ e` (`main.tex` lines 637–648):
`9 · (1920 / 7) (∫ x² ⟨ξ, a⟩ (b · w))² ≤ excess` and, with `59 = 32 + 3 · 9`,
`59 · (1920 / 7) (∫ x² ⟨ξ, a⟩ (b · w))² ≤ 32 mass + 3 excess`. -/
theorem cubicMoment_sq_le_of_orthogonal (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    {e a : EuclideanSpace ℝ (Fin 6)} (he : ‖e‖ = 1) (ha : ‖a‖ = 1) (hae : ⟪a, e⟫ = 0)
    (b : EuclideanSpace ℝ (Fin 6)) :
    9 * (1920 / 7) * cubicMoment u e a b ^ 2 ≤ residualExcess u b ∧
      59 * (1920 / 7) * cubicMoment u e a b ^ 2
        ≤ 32 * residualMass u b + 3 * residualExcess u b := by
  obtain ⟨h0, h1⟩ := inner_linkResidual_moments (d := 5) (k := 5) hu b
  have hs := contDiffOn_homExt_inner_linkResidual (d := 5) (k := 5) hu b
  have h2 := sphere_cubic_moment_sq_le_of_orthogonal he hs h1 hae
  obtain ⟨h3, h4⟩ := cubicComponent_le hs h0 h1
  rw [ha] at h2
  rw [residualExcess, residualMass, cubicMoment, finrank_euclideanSpace_fin]
  push_cast
  constructor <;> linarith

/-- **`lem:moment` before division by `c`** (`main.tex` lines 602–660): in singular frames
`Aᵗ b_i = s_i e_i`, with `Q = ∑ |∫ x (b_i · w) ξ|²` and `x = ⟨ξ, e_0⟩`. -/
theorem raw_moment_le (hu : IsSmoothLink 5 5 u)
    {e b : OrthonormalBasis (Fin 6) ℝ (EuclideanSpace ℝ (Fin 6))} {s : Fin 6 → ℝ}
    (hs : ∀ i, 0 ≤ s i) (hA : ∀ i, firstHarmonic u (e i) = s i • b i)
    (hA' : ∀ i, ContinuousLinearMap.adjoint (firstHarmonic u) (b i) = s i • e i) :
    (1 - ‖sphereAverage u‖ ^ 2)
        + 3 * (∫ ξ, ‖linkResidual u ξ‖ ^ 2 ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
        - s 0 ^ 2
      ≤ 24 * (23 / 200 * (∫ ξ, ‖linkResidual u ξ‖ ^ 2
              ∂(sphereMeasure (EuclideanSpace ℝ (Fin 6))))
            + 89 / 50 * (6 * ∑ i, ‖quadraticMoment u (e 0) (b i)‖ ^ 2)
            + 1 / 10 * ∑ i, residualExcess u (b i))
        + 48 * (‖sphereAverage u‖ * √(∑ i, ‖quadraticMoment u (e 0) (b i)‖ ^ 2))
        + 48 * ∑ i, s i * |cubicMoment u (e 0) (e i) (b i)| := by
  have he : ‖e 0‖ = 1 := e.orthonormal.1 0
  have h1 := moment_master_identity (d := 5) (k := 5) hu he
  have h2 := integral_sq_mul_normSq_linkResidual_le hu.contDiffOn he b
  have h3 := (abs_le.mp (abs_mean_coupling_le (d := 5) (k := 5) hu.contDiffOn he
    (sphereAverage u) b)).2
  have h4 := mixed_coupling_eq (d := 5) (k := 5) hu.contDiffOn (e 0) b hA'
  have h5 : ∑ i, s i * cubicMoment u (e 0) (e i) (b i)
      ≤ ∑ i, s i * |cubicMoment u (e 0) (e i) (b i)| :=
    Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (le_abs_self _) (hs i)
  rw [hA 0, norm_smul, b.orthonormal.1 0, mul_one, Real.norm_eq_abs, sq_abs, h4] at h1
  push_cast at h1
  linarith

end Five

/-- **The normalization in `eq:momentfive`** (`main.tex` lines 636–660): real numbers only. The
Cauchy–Schwarz inequality for the last five components and `2304 / 128 = 18`,
`2304 · 7 / 1920 · 6 = 252 / 5` turn `raw_moment_le`, divided by `c`, into `eq:momentfive`. -/
theorem moment_of_raw {c η ρ f y : ℝ} {σ p g κ : Fin 6 → ℝ} (hc : 0 < c) (hη : 0 ≤ η)
    (hσ : ∀ i, 0 ≤ σ i) (hp : ∀ i, 0 ≤ p i) (hg : ∀ i, 0 ≤ g i)
    (hsσ : ∑ i, σ i = 6 * (1 - ρ)) (hsg : ∑ i, g i = f)
    (hκ0 : 9 * 128 * κ 0 ^ 2 ≤ c * g 0)
    (hκ1 : ∀ i : Fin 5, 9 * (1920 / 7) * κ i.succ ^ 2 ≤ c * g i.succ)
    (hκ2 : ∀ i : Fin 5, 59 * (1920 / 7) * κ i.succ ^ 2 ≤ c * (32 * p i.succ + 3 * g i.succ))
    (hraw : c + 3 * (c * ρ) - c * σ 0
      ≤ 24 * (23 / 200 * (c * ρ) + 89 / 50 * (c * y) + 1 / 10 * (c * f))
        + 48 * (√(c * η) * √(c * y / 6)) + 48 * ∑ i, √(c * σ i) * |κ i|) :
    1 + 6 / 25 * ρ - σ 0 - 12 / 5 * f - √(2 * σ 0 * f)
        - √(252 / 5 * (1 - ρ)
            * min (f / 9) ((∑ i : Fin 5, (32 * p i.succ + 3 * g i.succ)) / 59))
      ≤ 24 * (89 / 50 * y + √(2 * η * y / 3)) := by
  -- the sums without the first index
  rw [Fin.sum_univ_succ] at hsσ hsg hraw
  set T := ∑ i : Fin 5, (32 * p i.succ + 3 * g i.succ) with hT
  set m := min (f / 9) (T / 59) with hm
  set A := ∑ i : Fin 5, σ i.succ with hA
  set G := ∑ i : Fin 5, g i.succ with hG
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i _ => hσ i.succ
  have hG0 : 0 ≤ G := Finset.sum_nonneg fun i _ => hg i.succ
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun i _ => by
    have := hp i.succ
    have := hg i.succ
    positivity
  have hσ0 := hσ 0
  have hg0 := hg 0
  have hf0 : 0 ≤ f := by linarith
  have hρ1 : 0 ≤ 1 - ρ := by linarith
  have hm0 : 0 ≤ m := le_min (by positivity) (by positivity)
  -- `∑ κ_i² ≤ (7 / 1920) c m` over the last five indices
  have hK : ∑ i : Fin 5, κ i.succ ^ 2 ≤ 7 / 1920 * c * m := by
    have h1 : ∑ i : Fin 5, κ i.succ ^ 2 ≤ 7 / 1920 * c * (G / 9) := by
      have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 5))) => hκ1 i
      rw [← Finset.mul_sum, ← Finset.mul_sum] at this
      rw [hG]
      linarith
    have h2 : ∑ i : Fin 5, κ i.succ ^ 2 ≤ 7 / 1920 * c * (T / 59) := by
      have := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 5))) => hκ2 i
      rw [← Finset.mul_sum, ← Finset.mul_sum] at this
      rw [hT]
      linarith
    have h3 : G / 9 ≤ f / 9 := by linarith
    rcases min_choice (f / 9) (T / 59) with h | h
    · rw [hm, h]
      exact h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    · rw [hm, h]
      exact h2
  -- the first index: `48 √(c σ₀) |κ₀| ≤ c √(2 σ₀ f)`
  have hB0 : 48 * (√(c * σ 0) * |κ 0|) ≤ c * √(2 * σ 0 * f) := by
    have e1 : 48 * (√(c * σ 0) * |κ 0|) = √(2304 * (c * σ 0) * κ 0 ^ 2) := by
      rw [show 2304 * (c * σ 0) * κ 0 ^ 2 = (48 * (√(c * σ 0) * |κ 0|)) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), sq_abs]; ring,
        Real.sqrt_sq (by positivity)]
    have e2 : c * √(2 * σ 0 * f) = √(c ^ 2 * (2 * σ 0 * f)) := by
      rw [show √(c ^ 2 * (2 * σ 0 * f)) = √(c ^ 2) * √(2 * σ 0 * f) from
        Real.sqrt_mul (sq_nonneg c) _, Real.sqrt_sq hc.le]
    rw [e1, e2]
    refine Real.sqrt_le_sqrt ?_
    have : 1152 * κ 0 ^ 2 ≤ c * f := by
      have := mul_le_mul_of_nonneg_left (show g 0 ≤ f by linarith) hc.le
      linarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 2 * (c * σ 0) by positivity)]
  -- the other indices, by Cauchy–Schwarz
  have hB1 : 48 * ∑ i : Fin 5, √(c * σ i.succ) * |κ i.succ|
      ≤ c * √(252 / 5 * (1 - ρ) * m) := by
    have h1 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun i : Fin 5 => √(c * σ i.succ))
      (fun i => |κ i.succ|)
    simp only [Real.sq_sqrt (mul_nonneg hc.le (hσ _)), sq_abs] at h1
    rw [← Finset.mul_sum] at h1
    have h2 : 48 * (√(c * A) * √(∑ i : Fin 5, κ i.succ ^ 2))
        = √(2304 * (c * A) * ∑ i : Fin 5, κ i.succ ^ 2) := by
      rw [show 2304 * (c * A) * ∑ i : Fin 5, κ i.succ ^ 2
          = (48 * (√(c * A) * √(∑ i : Fin 5, κ i.succ ^ 2))) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity),
          Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]; ring,
        Real.sqrt_sq (by positivity)]
    have h3 : c * √(252 / 5 * (1 - ρ) * m) = √(c ^ 2 * (252 / 5 * (1 - ρ) * m)) := by
      rw [show √(c ^ 2 * (252 / 5 * (1 - ρ) * m)) = √(c ^ 2) * √(252 / 5 * (1 - ρ) * m) from
        Real.sqrt_mul (sq_nonneg c) _, Real.sqrt_sq hc.le]
    refine (mul_le_mul_of_nonneg_left h1 (by norm_num)).trans ?_
    rw [h2, h3]
    refine Real.sqrt_le_sqrt ?_
    have hA6 : A ≤ 6 * (1 - ρ) := by linarith
    have h4 := mul_le_mul hA6 hK (Finset.sum_nonneg fun i _ => sq_nonneg _) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 2304 * c by positivity)]
  -- the mean term
  have hM : 48 * (√(c * η) * √(c * y / 6)) = c * (24 * √(2 * η * y / 3)) := by
    rw [← Real.sqrt_mul (by positivity), show c * η * (c * y / 6) = c ^ 2 * (η * y / 6) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le,
      show 2 * η * y / 3 = 2 ^ 2 * (η * y / 6) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
  rw [hM] at hraw
  have key : c * (1 + 6 / 25 * ρ - σ 0 - 12 / 5 * f - √(2 * σ 0 * f)
      - √(252 / 5 * (1 - ρ) * m)) ≤ c * (24 * (89 / 50 * y + √(2 * η * y / 3))) := by
    have e3 : f = g 0 + G := hsg.symm
    nlinarith
  exact le_of_mul_le_mul_left key hc

end HarmonicMap
