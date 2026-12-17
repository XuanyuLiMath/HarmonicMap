module

public import HarmonicMap.Defs.ConformalField
public import HarmonicMap.Defs.GradInner
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Calculus.Laplacian
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Pointwise calculus of the conformal fields

Homogeneity, smoothness and the pointwise identities of `Z_a = D(homExt u)(·) a` used in
`eq:conformal` and `eq:stress` (`main.tex` `lem:pairs`, lines 374–377 and 390–401). No harmonicity
is used here.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

@[expose] public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- `Z_a` is positively homogeneous of degree `-1`. -/
theorem conformalField_smul (u : E → F) (a : E) {r : ℝ} (hr : 0 < r) (x : E) :
    conformalField u a (r • x) = r⁻¹ • conformalField u a x := by
  simp only [conformalField]
  -- `homExt u` is positively degree-0 homogeneous: pre-composing with `r • ·` leaves it unchanged.
  have hhom : (fun y : E => homExt u (r • y)) = homExt u := funext fun y => homExt_smul_eq u hr y
  -- Degree `-1` scaling of the derivative, from `fderiv_comp_smul` and the homogeneity above.
  have hfd : fderiv ℝ (homExt u) x = r • fderiv ℝ (homExt u) (r • x) := by
    have h := fderiv_comp_smul (𝕜 := ℝ) (f := homExt u) (x := x) r
    rw [hhom] at h
    exact h
  -- Apply at `a`, then cancel `r⁻¹ * r = 1`.
  have happ : fderiv ℝ (homExt u) x a = r • fderiv ℝ (homExt u) (r • x) a := by
    rw [hfd, smul_apply]
  rw [happ, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]

/-- The degree-0 extension of `Z_a` is `|x| Z_a(x)` off the origin. -/
theorem homExt_conformalField (u : E → F) (a : E) {x : E} (hx : x ≠ 0) :
    homExt (conformalField u a) x = ‖x‖ • conformalField u a x := by
  rw [homExt, conformalField_smul u a (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_inv]

/-- `Z_a` is smooth off the origin. -/
theorem contDiffOn_conformalField {u : E → F} (hu : ContDiffOn ℝ ∞ (homExt u) ({0}ᶜ : Set E))
    (a : E) : ContDiffOn ℝ ∞ (conformalField u a) ({0}ᶜ : Set E) := by
  -- `fderiv (homExt u)` is `C^∞` on the open set `{0}ᶜ`, since `homExt u` is.
  have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (homExt u)) ({0}ᶜ : Set E) :=
    ((contDiffOn_infty_iff_fderiv_of_isOpen isOpen_compl_singleton).mp hu).2
  -- `Z_a x = (fderiv (homExt u) x) a`: evaluation at the constant `a` preserves smoothness.
  exact hfd.clm_apply contDiffOn_const

/-- Euler's relation in degree `-1`: the radial derivative of `Z_a` is `-Z_a`. -/
theorem fderiv_conformalField_apply_self {u : E → F}
    (hu : ContDiffOn ℝ ∞ (homExt u) ({0}ᶜ : Set E)) (a : E) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (conformalField u a) x x = -conformalField u a x := by
  -- `Z_a` is `C^∞` off the origin, hence differentiable at `x`.
  have hZsmooth : ContDiffOn ℝ ∞ (conformalField u a) ({0}ᶜ : Set E) :=
    contDiffOn_conformalField hu a
  have hG : DifferentiableAt ℝ (conformalField u a) x :=
    (hZsmooth.differentiableOn (by simp)).differentiableAt
      (isOpen_compl_singleton.mem_nhds (by simpa using hx))
  -- The radial curve `t ↦ t • x` is `toSpanSingleton ℝ x`; it has derivative `x = (…) 1` at
  -- `t = 1` and passes through `x = 1 • x`.
  have hcurve : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    have h : HasDerivAt (fun t : ℝ => (ContinuousLinearMap.toSpanSingleton ℝ x) t)
        ((ContinuousLinearMap.toSpanSingleton ℝ x) 1) 1 :=
      (ContinuousLinearMap.toSpanSingleton ℝ x).hasFDerivAt.hasDerivAt
    simpa [ContinuousLinearMap.toSpanSingleton_apply] using h
  -- Chain rule: `(Z_a ∘ (t ↦ t • x))'(1) = D(Z_a)(x) x` (base point `1 • x = x`).
  have hcomp : HasDerivAt (conformalField u a ∘ fun t : ℝ => t • x)
      (fderiv ℝ (conformalField u a) x x) 1 :=
    HasFDerivAt.comp_hasDerivAt_of_eq (1 : ℝ) hG.hasFDerivAt hcurve (one_smul ℝ x).symm
  -- Degree `-1` homogeneity: near `1`, the composition is `t ↦ t⁻¹ • Z_a x`.
  have hsmul : (conformalField u a ∘ fun t : ℝ => t • x)
      =ᶠ[nhds (1 : ℝ)] fun t => t⁻¹ • conformalField u a x := by
    filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with t ht
    have ht' : (0 : ℝ) < t := ht
    simp only [Function.comp_apply]
    exact conformalField_smul u a ht' x
  -- `(t ↦ t⁻¹ • c)'(1) = -c`, since `d/dt t⁻¹ = -(1²)⁻¹ = -1` at `t = 1`.
  have hexp : HasDerivAt (fun t : ℝ => t⁻¹ • conformalField u a x)
      (-conformalField u a x) 1 := by
    have hinv : HasDerivAt (fun t : ℝ => t⁻¹) (-(1 ^ 2)⁻¹) 1 := hasDerivAt_inv one_ne_zero
    simpa [one_pow, inv_one, neg_smul, one_smul] using hinv.smul_const (conformalField u a x)
  have hneg : HasDerivAt (conformalField u a ∘ fun t : ℝ => t • x)
      (-conformalField u a x) 1 :=
    (Filter.EventuallyEq.hasDerivAt_iff hsmul).mpr hexp
  exact hcomp.unique hneg

variable [FiniteDimensional ℝ E]

/-- On the sphere, `⟨∇g, ∇⟨ξ, a⟩⟩ = D(homExt g)(ξ) a` for a scalar `g`. -/
theorem gradInner_homExt_inner_right {g : E → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set E))
    (a : E) {ξ : E} (hξ : ξ ∈ sphere (0 : E) 1) :
    gradInner (homExt g) (homExt (fun x => (⟪x, a⟫ : ℝ))) ξ = fderiv ℝ (homExt g) ξ a := by
  -- Basic facts about `ξ` on the unit sphere.
  have hξ1 : ‖ξ‖ = 1 := mem_sphere_zero_iff_norm.mp hξ
  have hξ0 : ξ ≠ 0 := by
    intro h; rw [h, norm_zero] at hξ1; exact zero_ne_one hξ1
  have hξn : ‖ξ‖ ≠ 0 := by rw [hξ1]; exact one_ne_zero
  have hξsq : ‖ξ‖ ^ 2 ≠ 0 := pow_ne_zero 2 hξn
  -- `homExt ⟨·, a⟩` equals `‖·‖⁻¹ ⟪·, a⟫` off the origin (as functions, everywhere here).
  have hfun : (homExt (fun x => (⟪x, a⟫ : ℝ))) = fun y : E => ‖y‖⁻¹ * (⟪y, a⟫ : ℝ) := by
    funext x
    simp only [homExt]
    rw [real_inner_smul_left]
  -- Derivative of the linear coordinate `⟨·, a⟩` is `innerSL ℝ a`.
  have hP : HasFDerivAt (fun y : E => (⟪y, a⟫ : ℝ)) (innerSL ℝ a) ξ := by
    have hfe : (fun y : E => (⟪y, a⟫ : ℝ)) = ⇑(innerSL ℝ a) := by
      funext y; rw [innerSL_apply_apply]; exact real_inner_comm a y
    rw [hfe]; exact (innerSL ℝ a).hasFDerivAt
  -- Derivative of the norm at `ξ` via `√(‖·‖²)`.
  have hNorm : HasFDerivAt (fun y : E => ‖y‖)
      ((1 / (2 * Real.sqrt (‖ξ‖ ^ 2))) • (2 • innerSL ℝ ξ)) ξ := by
    have e1 : (fun y : E => ‖y‖) = fun y : E => Real.sqrt (‖y‖ ^ 2) := by
      funext y; rw [Real.sqrt_sq (norm_nonneg y)]
    rw [e1]; exact (hasStrictFDerivAt_norm_sq ξ).hasFDerivAt.sqrt hξsq
  -- Derivative of `‖·‖⁻¹` by the chain rule.
  have hN : HasFDerivAt (fun y : E => (‖y‖)⁻¹)
      ((-(‖ξ‖ ^ 2)⁻¹) • ((1 / (2 * Real.sqrt (‖ξ‖ ^ 2))) • (2 • innerSL ℝ ξ))) ξ :=
    (hasDerivAt_inv hξn).comp_hasFDerivAt ξ hNorm
  -- Product rule for `homExt ⟨·, a⟩ = ‖·‖⁻¹ ⟪·, a⟫`.
  have hmul : HasFDerivAt (homExt (fun x => (⟪x, a⟫ : ℝ)))
      ((‖ξ‖)⁻¹ • innerSL ℝ a
        + (⟪ξ, a⟫ : ℝ) • ((-(‖ξ‖ ^ 2)⁻¹)
            • ((1 / (2 * Real.sqrt (‖ξ‖ ^ 2))) • (2 • innerSL ℝ ξ)))) ξ := by
    rw [hfun]; exact hN.mul hP
  -- Evaluate the derivative on an arbitrary vector: the projection off the radial direction.
  have key : ∀ v : E, fderiv ℝ (homExt (fun x => (⟪x, a⟫ : ℝ))) ξ v
      = (⟪v, a⟫ : ℝ) - ⟪ξ, v⟫ * ⟪ξ, a⟫ := by
    intro v
    rw [hmul.fderiv]
    simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, hξ1, one_pow,
      Real.sqrt_one, inv_one, mul_one, one_mul, nsmul_eq_mul, Nat.cast_ofNat]
    rw [real_inner_comm a v]
    ring
  -- Assemble the gradient inner product over the standard orthonormal basis.
  simp only [gradInner, RCLike.inner_apply, conj_trivial, key]
  set e := stdOrthonormalBasis ℝ E
  set T := fderiv ℝ (homExt g) ξ
  -- Split the sum into the linear part and the radial part.
  have hsplit : ∑ i, ((⟪e i, a⟫ : ℝ) - ⟪ξ, e i⟫ * ⟪ξ, a⟫) * T (e i)
      = (∑ i, (⟪e i, a⟫ : ℝ) * T (e i)) - ⟪ξ, a⟫ * ∑ i, (⟪ξ, e i⟫ : ℝ) * T (e i) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit]
  -- The linear part reconstructs `T a` by expanding `a` in the basis.
  have hA : ∑ i, (⟪e i, a⟫ : ℝ) * T (e i) = T a := by
    conv_rhs => rw [← e.sum_repr' a, map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  -- The radial part reconstructs `T ξ`, which vanishes by Euler's identity.
  have hXi : ∑ i, (⟪ξ, e i⟫ : ℝ) * T (e i) = 0 := by
    have hrepr : ∑ i, (⟪ξ, e i⟫ : ℝ) * T (e i) = T ξ := by
      conv_rhs => rw [← e.sum_repr' ξ, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, real_inner_comm (e i) ξ]
    rw [hrepr]
    exact fderiv_homExt_apply_self_eq_zero hg hξ0
  rw [hA, hXi, mul_zero, sub_zero]

/-- `⟨∇U, ∇(⟨x, a⟩ Z_a)⟩ = |Z_a|² + ½ ⟨x, a⟩ ∂_a |∇U|²` off the origin, for `U = homExt u`. -/
theorem gradInner_inner_smul_conformalField {u : E → F}
    (hu : ContDiffOn ℝ ∞ (homExt u) ({0}ᶜ : Set E)) (a : E) {x : E} (hx : x ≠ 0) :
    gradInner (homExt u) (fun y => (⟪y, a⟫ : ℝ) • conformalField u a y) x
      = ‖conformalField u a x‖ ^ 2
        + 1 / 2 * (⟪x, a⟫ * fderiv ℝ (gradNormSq (homExt u)) x a) := by
  sorry

/-- The derivative in direction `a` of the degree-0 extension of `⟨x, a⟩ |∇U|²`, on the sphere. -/
theorem fderiv_homExt_inner_mul_gradNormSq {u : E → F}
    (hu : ContDiffOn ℝ ∞ (homExt u) ({0}ᶜ : Set E)) (a : E) {ξ : E} (hξ : ξ ∈ sphere (0 : E) 1) :
    fderiv ℝ (homExt (fun x => (⟪x, a⟫ : ℝ) * gradNormSq (homExt u) x)) ξ a
      = ‖a‖ ^ 2 * gradNormSq (homExt u) ξ + ⟪ξ, a⟫ * fderiv ℝ (gradNormSq (homExt u)) ξ a
        + gradNormSq (homExt u) ξ * ⟪ξ, a⟫ ^ 2 := by
  sorry

end HarmonicMap
