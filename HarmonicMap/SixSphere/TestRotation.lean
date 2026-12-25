module

public import HarmonicMap.SixSphere.TestPairing

/-!
# The reduced forms of the array `f u` for a linear function `f`

`main.tex` lines 1502–1523: the pairings of `Y_{f u}`, `f = ⟨ξ, g⟩`, with the array of the link,
with the mean and with a linear array, and its own reduced trace.
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {k : ℕ} {u : (𝔼 6) → 𝔼 k}

/-- The forms of `fu = ⟨·,g⟩ • u` against `P = Y_u` and `Y_ū`. -/
theorem reducedBilin_inner_smul_self (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r : ℝ) (g : 𝔼 6) :
    reducedBilin (d := 6) r (hShift 6) u u 0 (fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) 0 = 0 ∧
      reducedBilin (d := 6) r (hShift 6) u (fun _ => sphereAverage u) 0
          (fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) 0
        = 6.25 * r * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, sphereAverage u⟫ ∂(sphereMeasure (𝔼 6)) := by
  have hsh6 : hShift 6 = 6.25 := by norm_num [hShift]
  have hρc := contDiffOn_homExt_inner_left g
  have hfu : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) {0}ᶜ := hρc.smul hu.contDiffOn
  have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), g⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have ce : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  refine ⟨?_, ?_⟩
  · rw [reducedBilin_self hu hharm r (hShift 6) hfu 0 (EuclideanSpace.basisFun (Fin 7) ℝ)]
    simp only [zero_apply, inner_zero_right, Finset.sum_const_zero, mul_zero, add_zero]
    have hint : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (r * hShift 6 - (r - 2) * gradNormSq (homExt u) ξ) * ⟪u ξ, (⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ⟫
          = r * hShift 6 * ⟪(ξ : 𝔼 6), g⟫
            - (r - 2) * (gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), g⟫) := fun ξ => by
      have hn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
      rw [real_inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => r * hShift 6 * ⟪(ξ : 𝔼 6), g⟫)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (continuous_const.mul cg)
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        (r - 2) * (gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), g⟫)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (ce.mul cg))
    have hz1 : ∫ ξ, r * hShift 6 * ⟪(ξ : 𝔼 6), g⟫ ∂(sphereMeasure (𝔼 6)) = 0 := by
      rw [integral_const_mul, sphere_inner_mean_zero 6 g, mul_zero]
    have hz2 : ∫ ξ, (r - 2) * (gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), g⟫)
        ∂(sphereMeasure (𝔼 6)) = 0 := by
      rw [integral_const_mul, integral_gradNormSq_mul_inner_eq_zero hu hharm g, mul_zero]
    rw [integral_congr_ae (Filter.Eventually.of_forall hint), integral_sub i1 i2, hz1, hz2,
      sub_zero]
  · rw [reducedBilin_const hu hharm r (hShift 6) (sphereAverage u) hfu 0, hsh6]
    have hint : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (⟪sphereAverage u, (⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ⟫
            + (r - 1) * (⟪u ξ, sphereAverage u⟫ * ⟪u ξ, (⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ⟫))
          = r * (⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, sphereAverage u⟫) := fun ξ => by
      have hn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
      rw [real_inner_smul_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hn,
        real_inner_comm (sphereAverage u) (u ξ)]; ring
    rw [integral_congr_ae (Filter.Eventually.of_forall hint), integral_const_mul]; ring

/-- The gradient-norm of `fu = ⟨·,g⟩ • u` splits on the sphere, since `u ⟂ du`. -/
private theorem gradNormSq_inner_smul (hu : IsSmoothLink 6 k u) (g : 𝔼 6)
    (ξ : sphere (0 : 𝔼 6) 1) :
    gradNormSq (homExt fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) (ξ : 𝔼 6)
      = gradNormSq (homExt fun ζ : 𝔼 6 => (⟪ζ, g⟫ : ℝ)) (ξ : 𝔼 6)
        + ⟪(ξ : 𝔼 6), g⟫ ^ 2 * gradNormSq (homExt u) (ξ : 𝔼 6) := by
  have hρc := contDiffOn_homExt_inner_left g
  have hn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
  have d1 := hasFDerivAt_homExt_sphere hρc ξ.2
  have d2 := hasFDerivAt_homExt_sphere hu.contDiffOn ξ.2
  have v1 : (homExt fun ζ : 𝔼 6 => (⟪ζ, g⟫ : ℝ)) (ξ : 𝔼 6) = ⟪(ξ : 𝔼 6), g⟫ := by
    simp [homExt, mem_sphere_zero_iff_norm.mp ξ.2]
  have v2 : (homExt u) (ξ : 𝔼 6) = u ξ := homExt_apply_sphere u ξ.2
  have e1 : ∀ v, fderiv ℝ (homExt fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) (ξ : 𝔼 6) v
      = (⟪(ξ : 𝔼 6), g⟫ : ℝ) • fderiv ℝ (homExt u) (ξ : 𝔼 6) v
        + fderiv ℝ (homExt fun ζ : 𝔼 6 => (⟪ζ, g⟫ : ℝ)) (ξ : 𝔼 6) v • u ξ := fun v => by
    refine (congrArg (fun T => T v) (d1.fun_smul d2).fderiv).trans ?_
    simp only [v1, v2, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
  rw [gradNormSq, gradNormSq, gradNormSq, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e1]
  have hZu : ⟪fderiv ℝ (homExt u) (ξ : 𝔼 6) (stdOrthonormalBasis ℝ (𝔼 6) j), u ξ⟫ = 0 := by
    rw [real_inner_comm]
    exact inner_conformalField_eq_zero hu (stdOrthonormalBasis ℝ (𝔼 6) j) ξ.2
  rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, real_inner_smul_left,
    real_inner_smul_right, hZu, hn]
  simp only [Real.norm_eq_abs, sq_abs]
  ring

/-- `H^{[r]}(fu) = 12.25 r ∫⟨ξ,g⟩² - (r-2) ∫|∇u|²⟨ξ,g⟩²` for `fu = ⟨·,g⟩ • u`. -/
theorem reducedTrace_inner_smul (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r : ℝ) (g : 𝔼 6) :
    reducedTrace (d := 6) r (hShift 6) u (fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) 0
      = 12.25 * r * (∫ ξ, ⟪(ξ : 𝔼 6), g⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - (r - 2) * ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), g⟫ ^ 2
            ∂(sphereMeasure (𝔼 6)) := by
  have hρc := contDiffOn_homExt_inner_left g
  have hfu : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) {0}ᶜ := hρc.smul hu.contDiffOn
  have hsh6 : hShift 6 = 25 / 4 := by norm_num [hShift]
  have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), g⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have ce : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hu.contDiffOn).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have cgrg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 =>
      gradNormSq (homExt fun ζ : 𝔼 6 => (⟪ζ, g⟫ : ℝ)) ξ :=
    (continuousOn_gradNormSq hρc).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  rw [reducedTrace_eq hu hharm hfu r (hShift 6) 0]
  have ecp0 : ∫ ξ, currentPairing (d := 6) u (fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) 0 ξ
      ∂(sphereMeasure (𝔼 6)) = 0 := by simp [currentPairing]
  have esq0 : ∫ ξ, (∑ α, ‖conformalField u
        ((0 : (𝔼 6) →L[ℝ] 𝔼 k).adjoint (EuclideanSpace.single α 1)) ξ‖ ^ 2)
        ∂(sphereMeasure (𝔼 6)) = 0 := by
    have hz : ∀ ξ : sphere (0 : 𝔼 6) 1, (∑ α, ‖conformalField u
        ((0 : (𝔼 6) →L[ℝ] 𝔼 k).adjoint (EuclideanSpace.single α 1)) ξ‖ ^ 2) = 0 := fun ξ => by
      simp [conformalField]
    simp only [hz, integral_zero]
  rw [ecp0, esq0, mul_zero, mul_zero, add_zero, add_zero]
  -- `‖fu ξ‖² = ⟨ξ,g⟩²`
  have hnorm : ∀ ξ : sphere (0 : 𝔼 6) 1, ‖(⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ‖ ^ 2 = ⟪(ξ : 𝔼 6), g⟫ ^ 2 := by
    intro ξ
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs,
      mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)]; ring
  have hgradint : ∫ ξ, (gradNormSq (homExt fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) ξ
        + hShift 6 * ‖(⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ‖ ^ 2) ∂(sphereMeasure (𝔼 6))
      = (∫ ξ, gradNormSq (homExt fun ζ : 𝔼 6 => (⟪ζ, g⟫ : ℝ)) ξ ∂(sphereMeasure (𝔼 6)))
        + (∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), g⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        + hShift 6 * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have e : ∀ ξ : sphere (0 : 𝔼 6) 1, gradNormSq (homExt fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) ξ
          + hShift 6 * ‖(⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ‖ ^ 2
        = gradNormSq (homExt fun ζ : 𝔼 6 => (⟪ζ, g⟫ : ℝ)) ξ
          + gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), g⟫ ^ 2
          + hShift 6 * ⟪(ξ : 𝔼 6), g⟫ ^ 2 := fun ξ => by
      rw [gradNormSq_inner_smul hu g ξ, hnorm ξ]; ring
    have iAB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        gradNormSq (homExt fun ζ : 𝔼 6 => (⟪ζ, g⟫ : ℝ)) ξ
          + gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), g⟫ ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (cgrg.add (ce.mul (cg.pow 2)))
    have iC : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => hShift 6 * ⟪(ξ : 𝔼 6), g⟫ ^ 2)
        (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (cg.pow 2))
    have iA : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        gradNormSq (homExt fun ζ : 𝔼 6 => (⟪ζ, g⟫ : ℝ)) ξ) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ cgrg
    have iB : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), g⟫ ^ 2)
        (sphereMeasure (𝔼 6)) := integrable_sphere_of_continuous 6 _ (ce.mul (cg.pow 2))
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_add iAB iC,
      integral_add iA iB, integral_const_mul]
  rw [hgradint]
  -- `∫|∇⟨·,g⟩|² = 6 ∫⟨ξ,g⟩²`
  have hlin : ∫ ξ, gradNormSq (homExt fun ζ : 𝔼 6 => (⟪ζ, g⟫ : ℝ)) ξ ∂(sphereMeasure (𝔼 6))
      = 6 * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have hfun : (fun ζ : 𝔼 6 => (⟪ζ, g⟫ : ℝ)) = fun ζ => innerSL ℝ g ζ := by
      funext ζ; rw [innerSL_apply_apply, real_inner_comm]
    rw [hfun, show (fun ξ : sphere (0 : 𝔼 6) 1 => gradNormSq (homExt fun ζ => innerSL ℝ g ζ) ξ)
        = fun ξ : sphere (0 : 𝔼 6) 1 =>
          gradInner (homExt fun ζ => innerSL ℝ g ζ) (homExt fun ζ => innerSL ℝ g ζ) ξ from
        funext fun ξ => (gradInner_self _ _).symm]
    rw [sphere_green_identity 6 _ _ (contDiffOn_homExt_clm (innerSL ℝ g))
      (contDiffOn_homExt_clm (innerSL ℝ g)), ← integral_neg]
    refine (integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)).trans
      (integral_const_mul 6 _)
    beta_reduce
    rw [laplacian_homExt_linear (innerSL ℝ g) (ξ : 𝔼 6) ξ.2, finrank_euclideanSpace_fin,
      real_inner_smul_left, real_inner_self_eq_norm_sq, innerSL_apply_apply, Real.norm_eq_abs,
      sq_abs, real_inner_comm (ξ : 𝔼 6) g]
    push_cast; ring
  -- `scalarJacobiForm h u ⟨u,fu⟩ = (6+h)∫⟨ξ,g⟩² - ∫|∇u|²⟨ξ,g⟩²`
  have hscal : scalarJacobiForm (hShift 6) u (fun ξ => ⟪u ξ, (⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ⟫)
      = ((6 : ℕ) + hShift 6) * (∫ ξ, ⟪(ξ : 𝔼 6), g⟫ ^ 2 ∂(sphereMeasure (𝔼 6)))
        - ∫ ξ, gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), g⟫ ^ 2 ∂(sphereMeasure (𝔼 6)) := by
    have hcongr : scalarJacobiForm (hShift 6) u (fun ξ => ⟪u ξ, (⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ⟫)
        = scalarJacobiForm (hShift 6) u (fun ξ : 𝔼 6 => (⟪ξ, g⟫ : ℝ)) := by
      rw [← scalarJacobiBilin_self, ← scalarJacobiBilin_self,
        scalarJacobiBilin_comm, scalarJacobiBilin_congr_left (hShift 6)
          (fun ξ hξ => by rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
            mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ), one_pow, mul_one]),
        scalarJacobiBilin_comm, scalarJacobiBilin_congr_left (hShift 6)
          (fun ξ hξ => by rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
            mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ), one_pow, mul_one])]
    rw [hcongr, ← scalarJacobiBilin_self,
      scalarJacobiBilin_linear hu.contDiffOn (hShift 6) g (contDiffOn_homExt_inner_left g)]
    have e : ∀ ξ : sphere (0 : 𝔼 6) 1, (⟪(ξ : 𝔼 6), g⟫ : ℝ)
          * (((6 : ℕ) + hShift 6 - gradNormSq (homExt u) ξ) * ⟪(ξ : 𝔼 6), g⟫)
        = ((6 : ℕ) + hShift 6) * ⟪(ξ : 𝔼 6), g⟫ ^ 2
          - gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), g⟫ ^ 2 := fun ξ => by push_cast; ring
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ((6 : ℕ) + hShift 6 : ℝ) * ⟪(ξ : 𝔼 6), g⟫ ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (cg.pow 2))
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        gradNormSq (homExt u) ξ * ⟪(ξ : 𝔼 6), g⟫ ^ 2) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (ce.mul (cg.pow 2))
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_sub i1 i2, integral_const_mul]
  rw [hscal, hlin, hsh6]
  push_cast; ring

/-- `H^{[r]}(Y_L + C_M, Y_{fu})` for `fu = ⟨·,g⟩ • u`. -/
theorem reducedBilin_clm_inner_smul (hu : IsSmoothLink 6 k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (r : ℝ) (g : 𝔼 6) (L M : (𝔼 6) →L[ℝ] 𝔼 k) :
    reducedBilin (d := 6) r (hShift 6) u (fun ζ => L ζ) M (fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) 0
      = 12.25 * r * (∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 6)))
        - 14 * (r - 1) * (∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ - sphereAverage u, L ξ⟫
            ∂(sphereMeasure (𝔼 6)))
        + 15.75 * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ - sphereAverage u, M ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
  have hρc := contDiffOn_homExt_inner_left g
  have hfu : ContDiffOn ℝ ∞ (homExt fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) {0}ᶜ := hρc.smul hu.contDiffOn
  have hLc := contDiffOn_homExt_clm (d := 6) L
  have cg : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => (⟪(ξ : 𝔼 6), g⟫ : ℝ) :=
    continuous_subtype_val.inner continuous_const
  have cu : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => u ξ :=
    continuous_sphere_restrict hu.contDiffOn.continuousOn
  have cL : Continuous fun ξ : sphere (0 : 𝔼 6) 1 => L ξ := L.continuous.comp continuous_subtype_val
  -- Term A : the gradient group
  have hA : ∫ ξ, (gradInner (homExt fun ζ => L ζ) (homExt fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) ξ
        + hShift 6 * ⟪L ξ, (⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ⟫) ∂(sphereMeasure (𝔼 6))
      = 12.25 * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
    have igrad : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        gradInner (homExt fun ζ => L ζ) (homExt fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) ξ)
        (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuousOn 6 _ (continuousOn_gradInner hLc hfu isOpen_compl_singleton)
    have iY : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        hShift 6 * ⟪L ξ, (⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ⟫) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _
        (continuous_const.mul (cL.inner (cg.smul cu)))
    have hgrad : ∫ ξ, gradInner (homExt fun ζ => L ζ) (homExt fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) ξ
          ∂(sphereMeasure (𝔼 6))
        = 6 * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
      rw [sphere_green_identity 6 (fun ζ => L ζ) (fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) hLc hfu,
        ← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      beta_reduce
      rw [laplacian_homExt_linear L (ξ : 𝔼 6) ξ.2, finrank_euclideanSpace_fin,
        real_inner_smul_left, real_inner_smul_right, real_inner_comm (L ξ) (u ξ)]
      push_cast; ring
    have hY : ∫ ξ, hShift 6 * ⟪L ξ, (⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ⟫ ∂(sphereMeasure (𝔼 6))
        = hShift 6 * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
      beta_reduce
      rw [real_inner_smul_right, real_inner_comm (L ξ) (u ξ)]
    rw [integral_add igrad iY, hgrad, hY, show hShift 6 = (6.25 : ℝ) from by norm_num [hShift]]
    ring
  -- Term B : the scalar form
  have hB : scalarJacobiBilin (hShift 6) u (fun ξ => ⟪u ξ, L ξ⟫)
        (fun ξ => ⟪u ξ, (⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ⟫)
      = 12.25 * (∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, L ξ⟫ ∂(sphereMeasure (𝔼 6)))
        - 14 * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ - sphereAverage u, L ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
    have hcongr : scalarJacobiBilin (hShift 6) u (fun ξ => ⟪u ξ, L ξ⟫)
          (fun ξ => ⟪u ξ, (⟪(ξ : 𝔼 6), g⟫ : ℝ) • u ξ⟫)
        = scalarJacobiBilin (hShift 6) u (fun ξ => ⟪u ξ, L ξ⟫) (fun ξ : 𝔼 6 => (⟪ξ, g⟫ : ℝ)) := by
      rw [scalarJacobiBilin_comm (hShift 6) (fun ξ => ⟪u ξ, L ξ⟫),
        scalarJacobiBilin_congr_left (hShift 6)
          (fun ξ hξ => by rw [real_inner_smul_right, real_inner_self_eq_norm_sq,
            mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ hξ), one_pow, mul_one]),
        scalarJacobiBilin_comm]
    rw [hcongr, scalarJacobiBilin_inner_clm hu hharm (hShift 6) L (contDiffOn_homExt_inner_left g)]
    have e : ∀ ξ : sphere (0 : 𝔼 6) 1, (⟪(ξ : 𝔼 6), g⟫ : ℝ)
          * (((6 : ℕ) + hShift 6) * ⟪u ξ, L ξ⟫ - 2 * ∑ i,
            ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫)
        = ((6 : ℕ) + hShift 6) * (⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, L ξ⟫)
          - 2 * (⟪(ξ : 𝔼 6), g⟫ * ∑ i,
            ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫) :=
      fun ξ => by push_cast; ring
    have i1 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 =>
        ((6 : ℕ) + hShift 6 : ℝ) * (⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ, L ξ⟫)) (sphereMeasure (𝔼 6)) :=
      integrable_sphere_of_continuous 6 _ (continuous_const.mul (cg.mul (cu.inner cL)))
    have i2 : Integrable (fun ξ : sphere (0 : 𝔼 6) 1 => (2 : ℝ) * (⟪(ξ : 𝔼 6), g⟫
        * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫))
        (sphereMeasure (𝔼 6)) :=
      (integrable_sphere_of_continuous 6 _ (cg.mul (continuous_finsetSum _ fun i _ =>
        ((continuous_sphere_restrict
          ((contDiffOn_homExt_conformalField hu.contDiffOn _).continuousOn)).inner
          continuous_const)))).const_mul 2
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_sub i1 i2,
      integral_const_mul, integral_const_mul, integral_inner_mul_sum_conformalField hu g L,
      show ((6 : ℕ) + hShift 6 : ℝ) = 12.25 from by push_cast; norm_num [hShift]]
    ring
  -- Term C : the current pairing
  have cpfu : ∀ ξ : sphere (0 : 𝔼 6) 1,
      currentPairing (d := 6) u (fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) M ξ
      = ⟪(ξ : 𝔼 6), g⟫ * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
          M (EuclideanSpace.single i 1)⟫ := fun ξ => by
    have hn : ‖u ξ‖ = 1 := mem_sphere_zero_iff_norm.mp (hu.mapsTo_sphere ξ ξ.2)
    rw [currentPairing, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hZu : ⟪conformalField u (EuclideanSpace.single i 1) ξ, u ξ⟫ = 0 := by
      rw [real_inner_comm]; exact inner_conformalField_eq_zero hu _ ξ.2
    simp only [real_inner_smul_right, real_inner_self_eq_norm_sq, hn, hZu]
    ring
  have hcpint : ∫ ξ, currentPairing (d := 6) u (fun ζ => (⟪ζ, g⟫ : ℝ) • u ζ) M ξ
        ∂(sphereMeasure (𝔼 6))
      = 7 * ∫ ξ, ⟪(ξ : 𝔼 6), g⟫ * ⟪u ξ - sphereAverage u, M ξ⟫ ∂(sphereMeasure (𝔼 6)) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall cpfu),
      integral_inner_mul_sum_conformalField hu g M]
  -- the two vanishing groups
  have hcp0 : ∫ ξ, currentPairing (d := 6) u (fun ζ => L ζ) 0 ξ ∂(sphereMeasure (𝔼 6)) = 0 := by
    simp [currentPairing]
  have hadj0 : ∫ ξ, (∑ α, ⟪conformalField u (M.adjoint (EuclideanSpace.single α 1)) ξ,
        conformalField u ((0 : (𝔼 6) →L[ℝ] 𝔼 k).adjoint (EuclideanSpace.single α 1)) ξ⟫)
        ∂(sphereMeasure (𝔼 6)) = 0 := by
    have hz : ∀ ξ : sphere (0 : 𝔼 6) 1,
        (∑ α, ⟪conformalField u (M.adjoint (EuclideanSpace.single α 1)) ξ,
        conformalField u ((0 : (𝔼 6) →L[ℝ] 𝔼 k).adjoint (EuclideanSpace.single α 1)) ξ⟫) = 0 :=
      fun ξ => by simp [conformalField]
    simp only [hz, integral_zero]
  rw [reducedBilin_eq hu hharm r (hShift 6) hLc hfu M 0]
  rw [hA, hB, hcpint, hcp0, hadj0, add_zero, mul_zero, add_zero,
    show ((hShift 6 : ℝ) - (6 : ℕ) + 2) = 2.25 from by push_cast; norm_num [hShift]]
  ring

end HarmonicMap
