module

public import HarmonicMap.Link.ArrayLinear

/-!
# Forms on the columns `q b - y V`

Bilinear identities for the shifted Jacobi form and the scalar form of a smooth link: products of a
field with a height `u · b`, and pairings with linear functions. They are used in the column formula
(`main.tex` lines 1237–1262).
-/

open MeasureTheory Metric
open scoped ContDiff Laplacian RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

/-- `ℝ^{n+1}`, the ambient space of `S^n`. -/
local notation "𝔼 " n:max => EuclideanSpace ℝ (Fin (n + 1))

variable {d k : ℕ} {u : (𝔼 d) → 𝔼 k}

/-- Differentiability of a smooth extension at a point of the sphere. -/
theorem hasFDerivAt_homExt_sphere {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {g : (𝔼 d) → F} (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) : HasFDerivAt (homExt g) (fderiv ℝ (homExt g) ξ) ξ :=
  ((hg.contDiffAt (isOpen_compl_singleton.mem_nhds (ne_of_mem_sphere hξ one_ne_zero)))
    |>.differentiableAt (by simp)).hasFDerivAt

/-- The value of the extension on the sphere. -/
theorem homExt_apply_sphere {F : Type*} (g : (𝔼 d) → F) {ξ : 𝔼 d}
    (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) : homExt g ξ = g ξ := by
  simp [homExt, mem_sphere_zero_iff_norm.mp hξ]

/-- The pairing of a field with a multiple of a constant vector is a scalar form. -/
theorem shiftedJacobiBilin_smul_const (h : ℝ) (b : 𝔼 k) {V : (𝔼 d) → 𝔼 k} {g : (𝔼 d) → ℝ}
    (hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ) (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    shiftedJacobiBilin h u V (fun ξ => g ξ • b)
      = scalarJacobiBilin h u (fun ξ => ⟪V ξ, b⟫) g := by
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have h1 := hasFDerivAt_homExt_sphere hV ξ.2
  have h2 := hasFDerivAt_homExt_sphere hg ξ.2
  have e1 : ∀ v, fderiv ℝ (homExt fun ζ => g ζ • b) (ξ : 𝔼 d) v
      = fderiv ℝ (homExt g) (ξ : 𝔼 d) v • b := fun v =>
    congrArg (fun T => T v) (h2.smul_const b).fderiv
  have e2 : ∀ v, fderiv ℝ (homExt fun ζ => (⟪V ζ, b⟫ : ℝ)) (ξ : 𝔼 d) v
      = ⟪fderiv ℝ (homExt V) (ξ : 𝔼 d) v, b⟫ := fun v => by
    refine (congrArg (fun T => T v) (h1.inner ℝ (hasFDerivAt_const b (ξ : 𝔼 d))).fderiv).trans ?_
    simp
  have e3 : gradInner (homExt V) (homExt fun ζ => g ζ • b) (ξ : 𝔼 d)
      = gradInner (homExt fun ζ => (⟪V ζ, b⟫ : ℝ)) (homExt g) (ξ : 𝔼 d) := by
    simp only [gradInner, e1, e2, real_inner_smul_right, RCLike.inner_apply, conj_trivial]
  simp only [e3, real_inner_smul_right]
  ring

/-- A multiple of a unit vector. -/
theorem shiftedJacobiForm_smul_const (h : ℝ) {b : 𝔼 k} (hb : ‖b‖ = 1) {g : (𝔼 d) → ℝ}
    (hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ) :
    shiftedJacobiForm h u (fun ξ => g ξ • b) = scalarJacobiForm h u g := by
  rw [← shiftedJacobiBilin_self, shiftedJacobiBilin_smul_const h b
    (hg.smul contDiffOn_const) hg, ← scalarJacobiBilin_self]
  congr 1
  funext ξ
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hb]; ring

/-- `H(y V) = ∫ y² (|dV|² + h |V|²)` for a height `y = u · b` (`main.tex` lines 1251–1253). -/
theorem shiftedJacobiForm_height_smul (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ) (b : 𝔼 k) {V : (𝔼 d) → 𝔼 k}
    (hV : ContDiffOn ℝ ∞ (homExt V) {0}ᶜ) :
    shiftedJacobiForm h u (fun ξ => (⟪u ξ, b⟫ : ℝ) • V ξ)
      = ∫ ξ, ⟪u ξ, b⟫ ^ 2 * (gradNormSq (homExt V) ξ + h * ‖V ξ‖ ^ 2)
        ∂(sphereMeasure (𝔼 d)) := by
  have hy : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ)) ({0}ᶜ : Set (𝔼 d)) :=
    hu.contDiffOn.inner ℝ contDiffOn_const
  have hψ : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ) * ⟪V ξ, V ξ⟫) ({0}ᶜ : Set (𝔼 d)) :=
    hy.mul (hV.inner ℝ hV)
  have hyV : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, b⟫ : ℝ) • V ξ) ({0}ᶜ : Set (𝔼 d)) := hy.smul hV
  have h1 := scalarJacobiBilin_const hu hharm h b hψ
  have hp : ∀ ξ : sphere (0 : 𝔼 d) 1, gradNormSq (homExt fun ζ => (⟪u ζ, b⟫ : ℝ) • V ζ) ξ
      = ⟪u ξ, b⟫ ^ 2 * gradNormSq (homExt V) ξ
        + gradInner (homExt fun ζ => (⟪u ζ, b⟫ : ℝ))
          (homExt fun ζ => (⟪u ζ, b⟫ : ℝ) * ⟪V ζ, V ζ⟫) ξ := fun ξ => by
    have d1 := hasFDerivAt_homExt_sphere hy ξ.2
    have d2 := hasFDerivAt_homExt_sphere hV ξ.2
    have v1 := homExt_apply_sphere (fun ζ => (⟪u ζ, b⟫ : ℝ)) ξ.2
    have v2 := homExt_apply_sphere V ξ.2
    have e1 : ∀ v, fderiv ℝ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ) • V ζ) (ξ : 𝔼 d) v
        = ⟪u ξ, b⟫ • fderiv ℝ (homExt V) (ξ : 𝔼 d) v
          + fderiv ℝ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) (ξ : 𝔼 d) v • V ξ := fun v => by
      refine (congrArg (fun T => T v) (d1.fun_smul d2).fderiv).trans ?_
      simp only [v1, v2, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have e2 : ∀ v, fderiv ℝ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ) * ⟪V ζ, V ζ⟫) (ξ : 𝔼 d) v
        = ⟪u ξ, b⟫ * (2 * ⟪V ξ, fderiv ℝ (homExt V) (ξ : 𝔼 d) v⟫)
          + ⟪V ξ, V ξ⟫ * fderiv ℝ (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) (ξ : 𝔼 d) v := fun v => by
      refine (congrArg (fun T => T v) (d1.mul (d2.inner ℝ d2)).fderiv).trans ?_
      simp only [v1, v2, add_apply, smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.prod_apply, fderivInnerCLM_apply]
      rw [real_inner_comm (V ξ) (fderiv ℝ (homExt V) (ξ : 𝔼 d) v)]
      ring
    simp only [gradNormSq, gradInner, e1, e2, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_comm (V ξ)]
    simp only [Real.norm_eq_abs, sq_abs, RCLike.inner_apply, conj_trivial]
    ring
  have cy := hy.continuousOn
  have cV := hV.continuousOn
  have hcy : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => (⟪u ξ, b⟫ : ℝ) :=
    continuous_sphere_restrict cy
  have hcV : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => V ξ := continuous_sphere_restrict cV
  have hcG : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt V) ξ :=
    (continuousOn_gradNormSq hV).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have i1 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ⟪u ξ, b⟫ ^ 2 * gradNormSq (homExt V) ξ)
      (sphereMeasure (𝔼 d)) := integrable_sphere_of_continuous d _ ((hcy.pow 2).mul hcG)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => (⟪u ξ, b⟫ : ℝ) * (⟪u ξ, b⟫ * ⟪V ξ, V ξ⟫))
      (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuous d _ (hcy.mul (hcy.mul (hcV.inner hcV)))
  have i3 := integrable_gradInner_add_mul (c := fun ξ => h - gradNormSq (homExt u) ξ)
    (continuousOn_const.sub (continuousOn_gradNormSq hu.contDiffOn)) hy hψ
  have i4 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 =>
      gradInner (homExt fun ζ => (⟪u ζ, b⟫ : ℝ)) (homExt fun ζ => (⟪u ζ, b⟫ : ℝ) * ⟪V ζ, V ζ⟫) ξ
        + (h - gradNormSq (homExt u) ξ) * (⟪u ξ, b⟫ * (⟪u ξ, b⟫ * ⟪V ξ, V ξ⟫)))
      (sphereMeasure (𝔼 d)) :=
    i3.congr (Filter.Eventually.of_forall fun ξ => by
      simp only [RCLike.inner_apply, conj_trivial]; ring)
  have e1 : shiftedJacobiForm h u (fun ξ => (⟪u ξ, b⟫ : ℝ) • V ξ)
      = (∫ ξ, ⟪u ξ, b⟫ ^ 2 * gradNormSq (homExt V) ξ ∂(sphereMeasure (𝔼 d)))
        + scalarJacobiBilin h u (fun ξ => ⟪u ξ, b⟫) (fun ξ => (⟪u ξ, b⟫ : ℝ) * ⟪V ξ, V ξ⟫) := by
    rw [scalarJacobiBilin, ← integral_add i1 i4]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [hp, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, real_inner_self_eq_norm_sq]
    ring
  rw [e1, h1, ← integral_const_mul, ← integral_add i1 (i2.const_mul h)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [real_inner_self_eq_norm_sq]
  ring

/-- `∑_v ∂_v u · ∂_v (Lξ) = du : L` in any orthonormal basis, because `du(ξ) = 0`. -/
theorem sum_inner_conformalField_clm (hU : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ)
    (L : (𝔼 d) →L[ℝ] 𝔼 k) {ξ : 𝔼 d} (hξ : ξ ∈ sphere (0 : 𝔼 d) 1) :
    ∑ i, ⟪conformalField u (stdOrthonormalBasis ℝ (𝔼 d) i) ξ,
        conformalField (fun ζ => L ζ) (stdOrthonormalBasis ℝ (𝔼 d) i) ξ⟫
      = ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
          L (EuclideanSpace.single i 1)⟫ := by
  have hξ0 : ξ ≠ 0 := ne_of_mem_sphere hξ one_ne_zero
  have h4 := sum_inner_apply_orthonormalBasis (stdOrthonormalBasis ℝ (𝔼 d))
    (EuclideanSpace.basisFun (Fin (d + 1)) ℝ) (fderiv ℝ (homExt u) ξ) L
  simp only [EuclideanSpace.basisFun_apply] at h4
  have h5 : ∑ i, ⟪ξ, stdOrthonormalBasis ℝ (𝔼 d) i⟫
      * ⟪conformalField u (stdOrthonormalBasis ℝ (𝔼 d) i) ξ, L ξ⟫ = 0 := by
    have h6 := fderiv_homExt_apply_self_eq_zero hU hξ0
    have h7 : fderiv ℝ (homExt u) ξ ξ = ∑ i, ⟪ξ, stdOrthonormalBasis ℝ (𝔼 d) i⟫
        • conformalField u (stdOrthonormalBasis ℝ (𝔼 d) i) ξ := by
      have h8 : ∀ (T : (𝔼 d) →L[ℝ] 𝔼 k) (w : 𝔼 d), T w
          = ∑ i, ⟪w, stdOrthonormalBasis ℝ (𝔼 d) i⟫ • T (stdOrthonormalBasis ℝ (𝔼 d) i) :=
        fun T w => by
          conv_lhs => rw [← (stdOrthonormalBasis ℝ (𝔼 d)).sum_repr' w]
          simp only [map_sum, map_smul, real_inner_comm w]
      exact h8 _ _
    have h9 := congrArg (fun z => (⟪z, L ξ⟫ : ℝ)) (h7.symm.trans h6)
    simpa only [sum_inner, real_inner_smul_left, inner_zero_left] using h9
  simp only [conformalField_clm L _ hξ, inner_sub_right, real_inner_smul_right,
    Finset.sum_sub_distrib, h5, sub_zero]
  exact h4

/-- The scalar form of `u · Lξ` with any function `ψ`: the operator `-Δ + h - |∇u|²` gives
`(d + h) u · Lξ - 2 du : L` (`main.tex` lines 1256–1258). -/
theorem scalarJacobiBilin_inner_clm (hu : IsSmoothLink d k u)
    (hharm : IsHarmonicMapOn (homExt u) (sphere 0 1)) (h : ℝ) (L : (𝔼 d) →L[ℝ] 𝔼 k)
    {ψ : (𝔼 d) → ℝ} (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) :
    scalarJacobiBilin h u (fun ξ => ⟪u ξ, L ξ⟫) ψ
      = ∫ ξ, ψ ξ * ((d + h) * ⟪u ξ, L ξ⟫ - 2 * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
          L (EuclideanSpace.single i 1)⟫) ∂(sphereMeasure (𝔼 d)) := by
  have hU := hu.contDiffOn
  have hl := contDiffOn_homExt_clm L
  have hq : ContDiffOn ℝ ∞ (homExt fun ξ => (⟪u ξ, L ξ⟫ : ℝ)) {0}ᶜ := hU.inner ℝ hl
  have hV : ContDiffOn ℝ ∞ (homExt fun ζ => ψ ζ • L ζ) {0}ᶜ := hψ.smul hl
  have hW : ContDiffOn ℝ ∞ (homExt fun ζ => ψ ζ • u ζ) {0}ᶜ := hψ.smul hU
  have g1 := integral_gradInner_link hu hharm hV
  have g2 := sphere_green_identity d _ _ hl hW
  have hp : ∀ ξ : sphere (0 : 𝔼 d) 1,
      gradInner (homExt u) (homExt fun ζ => ψ ζ • L ζ) ξ
        + gradInner (homExt fun ζ => L ζ) (homExt fun ζ => ψ ζ • u ζ) ξ
      = gradInner (homExt fun ζ => (⟪u ζ, L ζ⟫ : ℝ)) (homExt ψ) ξ
        + 2 * (ψ ξ * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
            L (EuclideanSpace.single i 1)⟫) := fun ξ => by
    have h1 := hasFDerivAt_homExt_sphere hU ξ.2
    have h2 := hasFDerivAt_homExt_sphere hl ξ.2
    have h3 := hasFDerivAt_homExt_sphere hψ ξ.2
    have hvU := homExt_apply_sphere u ξ.2
    have hvL := homExt_apply_sphere (fun ζ => L ζ) ξ.2
    have hvψ := homExt_apply_sphere ψ ξ.2
    have d1 : ∀ v, fderiv ℝ (homExt fun ζ => ψ ζ • L ζ) ξ v
        = ψ ξ • conformalField (fun ζ => L ζ) v ξ + fderiv ℝ (homExt ψ) ξ v • L ξ := fun v => by
      refine (congrArg (fun T => T v) (h3.fun_smul h2).fderiv).trans ?_
      simp only [hvψ, hvL, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        conformalField]
    have d2 : ∀ v, fderiv ℝ (homExt fun ζ => ψ ζ • u ζ) ξ v
        = ψ ξ • conformalField u v ξ + fderiv ℝ (homExt ψ) ξ v • u ξ := fun v => by
      refine (congrArg (fun T => T v) (h3.fun_smul h1).fderiv).trans ?_
      simp only [hvψ, hvU, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        conformalField]
    rw [← sum_inner_conformalField_clm hU L ξ.2, gradInner, gradInner, gradInner, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h10 := fderiv_homExt_inner hU hl ξ.2 (stdOrthonormalBasis ℝ (𝔼 d) i)
    rw [d1, d2, h10, show fderiv ℝ (homExt u) (ξ : 𝔼 d) (stdOrthonormalBasis ℝ (𝔼 d) i)
        = conformalField u (stdOrthonormalBasis ℝ (𝔼 d) i) ξ from rfl,
      show fderiv ℝ (homExt fun ζ => L ζ) (ξ : 𝔼 d) (stdOrthonormalBasis ℝ (𝔼 d) i)
        = conformalField (fun ζ => L ζ) (stdOrthonormalBasis ℝ (𝔼 d) i) ξ from rfl]
    simp only [inner_add_right, real_inner_smul_right, RCLike.inner_apply, conj_trivial]
    rw [real_inner_comm (conformalField u _ _) (conformalField (fun ζ => L ζ) _ _),
      real_inner_comm (u ξ) (conformalField (fun ζ => L ζ) _ _)]
    ring
  have i1 := integrable_sphere_of_continuousOn d _ (continuousOn_gradInner hU hV
    isOpen_compl_singleton)
  have i2 := integrable_sphere_of_continuousOn d _ (continuousOn_gradInner hl hW
    isOpen_compl_singleton)
  have i3 := integrable_sphere_of_continuousOn d _ (continuousOn_gradInner hq hψ
    isOpen_compl_singleton)
  have i4 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ψ ξ
      * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫)
      (sphereMeasure (𝔼 d)) := by
    refine (((i1.add i2).sub i3).const_mul (1 / 2)).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Pi.add_apply, Pi.sub_apply, hp ξ]
    ring
  have hcq : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => (⟪u ξ, L ξ⟫ : ℝ) :=
    continuous_sphere_restrict hq.continuousOn
  have hcψ : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => ψ ξ :=
    continuous_sphere_restrict hψ.continuousOn
  have hce : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hU).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have i5 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => ⟪u ξ, L ξ⟫ * ψ ξ) (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuous d _ (hcq.mul hcψ)
  have i6 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt u) ξ * (⟪u ξ, L ξ⟫ * ψ ξ))
      (sphereMeasure (𝔼 d)) := integrable_sphere_of_continuous d _ (hce.mul (hcq.mul hcψ))
  have e1 : ∫ ξ, gradNormSq (homExt u) ξ * ⟪u ξ, ψ ξ • L ξ⟫ ∂(sphereMeasure (𝔼 d))
      = ∫ ξ, gradNormSq (homExt u) ξ * (⟪u ξ, L ξ⟫ * ψ ξ) ∂(sphereMeasure (𝔼 d)) :=
    integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
      simp only [real_inner_smul_right]; ring)
  have e2 : -∫ ξ, ⟪Δ (homExt fun ζ => L ζ) (ξ : 𝔼 d), ψ ξ • u ξ⟫ ∂(sphereMeasure (𝔼 d))
      = d * ∫ ξ, ⟪u ξ, L ξ⟫ * ψ ξ ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_neg, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [laplacian_homExt_linear L ξ ξ.2, real_inner_smul_left, real_inner_smul_right,
      real_inner_comm (u ξ) (L ξ)]
    simp
    ring
  have hsum := integral_congr_ae (μ := sphereMeasure (𝔼 d)) (Filter.Eventually.of_forall hp)
  rw [integral_add i1 i2, integral_add i3 (i4.const_mul 2), integral_const_mul, g1, g2, e1, e2]
    at hsum
  have e3 : scalarJacobiBilin h u (fun ξ => ⟪u ξ, L ξ⟫) ψ
      = (∫ ξ, gradInner (homExt fun ζ => (⟪u ζ, L ζ⟫ : ℝ)) (homExt ψ) ξ ∂(sphereMeasure (𝔼 d)))
        + (h * (∫ ξ, ⟪u ξ, L ξ⟫ * ψ ξ ∂(sphereMeasure (𝔼 d)))
          - ∫ ξ, gradNormSq (homExt u) ξ * (⟪u ξ, L ξ⟫ * ψ ξ) ∂(sphereMeasure (𝔼 d))) := by
    have i7 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => h * (⟪u ξ, L ξ⟫ * ψ ξ)
        - gradNormSq (homExt u) ξ * (⟪u ξ, L ξ⟫ * ψ ξ)) (sphereMeasure (𝔼 d)) :=
      (i5.const_mul h).sub i6
    rw [← integral_const_mul, ← integral_sub (i5.const_mul h) i6, ← integral_add i3 i7]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  have e4 : ∫ ξ, ψ ξ * ((d + h) * ⟪u ξ, L ξ⟫ - 2 * ∑ i,
        ⟪conformalField u (EuclideanSpace.single i 1) ξ, L (EuclideanSpace.single i 1)⟫)
        ∂(sphereMeasure (𝔼 d))
      = (d + h) * (∫ ξ, ⟪u ξ, L ξ⟫ * ψ ξ ∂(sphereMeasure (𝔼 d)))
        - 2 * ∫ ξ, ψ ξ * ∑ i, ⟪conformalField u (EuclideanSpace.single i 1) ξ,
          L (EuclideanSpace.single i 1)⟫ ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_sub (i5.const_mul _) (i4.const_mul 2)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun ξ => by ring)
  rw [e3, e4]
  linarith

/-- The scalar form depends only on the values on the sphere. -/
theorem scalarJacobiBilin_congr_left (h : ℝ) {p q : (𝔼 d) → ℝ}
    (hpq : ∀ ξ ∈ sphere (0 : 𝔼 d) 1, p ξ = q ξ) (ψ : (𝔼 d) → ℝ) :
    scalarJacobiBilin h u p ψ = scalarJacobiBilin h u q ψ := by
  have h1 : ∀ x : 𝔼 d, x ≠ 0 → homExt p x = homExt q x := fun x hx => by
    refine hpq _ ?_
    rw [mem_sphere_zero_iff_norm]; exact norm_smul_inv_norm (𝕜 := ℝ) hx
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  have hξ0 : (ξ : 𝔼 d) ≠ 0 := ne_of_mem_sphere ξ.2 one_ne_zero
  have h2 : homExt p =ᶠ[nhds (ξ : 𝔼 d)] homExt q := by
    filter_upwards [isOpen_compl_singleton.mem_nhds hξ0] with x hx using h1 x hx
  simp only [gradInner, h2.fderiv_eq, hpq ξ ξ.2]

/-- Symmetry of the scalar form. -/
theorem scalarJacobiBilin_comm (h : ℝ) (p q : (𝔼 d) → ℝ) :
    scalarJacobiBilin h u p q = scalarJacobiBilin h u q p :=
  integral_congr_ae (Filter.Eventually.of_forall fun ξ => by
    simp only [gradInner_comm (homExt p), mul_comm (p ξ)])

/-- The scalar form of a linear function with any function `ψ`. -/
theorem scalarJacobiBilin_linear (hu : ContDiffOn ℝ ∞ (homExt u) {0}ᶜ) (h : ℝ) (a : 𝔼 d)
    {ψ : (𝔼 d) → ℝ} (hψ : ContDiffOn ℝ ∞ (homExt ψ) {0}ᶜ) :
    scalarJacobiBilin h u (fun ξ => ⟪ξ, a⟫) ψ
      = ∫ ξ, ψ ξ * ((d + h - gradNormSq (homExt u) ξ) * ⟪(ξ : 𝔼 d), a⟫)
        ∂(sphereMeasure (𝔼 d)) := by
  have hl : ContDiffOn ℝ ∞ (homExt fun ξ : 𝔼 d => innerSL ℝ a ξ) {0}ᶜ :=
    contDiffOn_homExt_clm (innerSL ℝ a)
  have hl' : (fun ξ : 𝔼 d => (⟪ξ, a⟫ : ℝ)) = fun ξ => innerSL ℝ a ξ := by
    funext ξ; rw [innerSL_apply_apply, real_inner_comm]
  have g1 := sphere_green_identity d _ ψ hl hψ
  have hc : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => innerSL ℝ a (ξ : 𝔼 d) :=
    (innerSL ℝ a).continuous.comp continuous_subtype_val
  have hcψ : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => ψ ξ :=
    continuous_sphere_restrict hψ.continuousOn
  have hce : Continuous fun ξ : sphere (0 : 𝔼 d) 1 => gradNormSq (homExt u) ξ :=
    (continuousOn_gradNormSq hu).comp_continuous continuous_subtype_val fun ξ =>
      ne_of_mem_sphere ξ.2 one_ne_zero
  have i1 := integrable_sphere_of_continuousOn d _ (continuousOn_gradInner hl hψ
    isOpen_compl_singleton)
  have i2 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => (h - gradNormSq (homExt u) ξ)
      * (innerSL ℝ a (ξ : 𝔼 d) * ψ ξ)) (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuous d _ ((continuous_const.sub hce).mul (hc.mul hcψ))
  have i3 : Integrable (fun ξ : sphere (0 : 𝔼 d) 1 => (d : ℝ) * (innerSL ℝ a (ξ : 𝔼 d) * ψ ξ))
      (sphereMeasure (𝔼 d)) :=
    integrable_sphere_of_continuous d _ (continuous_const.mul (hc.mul hcψ))
  have e2 : -∫ ξ, ⟪Δ (homExt fun ζ : 𝔼 d => innerSL ℝ a ζ) (ξ : 𝔼 d), ψ ξ⟫ ∂(sphereMeasure (𝔼 d))
      = ∫ ξ, (d : ℝ) * (innerSL ℝ a (ξ : 𝔼 d) * ψ ξ) ∂(sphereMeasure (𝔼 d)) := by
    rw [← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [laplacian_homExt_linear (innerSL ℝ a) ξ ξ.2, RCLike.inner_apply, conj_trivial]
    simp
    ring
  rw [hl', scalarJacobiBilin, integral_add i1 i2, g1, e2, ← integral_add i3 i2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp only [innerSL_apply_apply, real_inner_comm a]
  ring

end HarmonicMap
