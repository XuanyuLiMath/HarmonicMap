module

public import HarmonicMap.Defs.ConformalField
public import HarmonicMap.Defs.GradInner
public import HarmonicMap.Calculus.HomExt
public import HarmonicMap.Calculus.Laplacian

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
  sorry

/-- The degree-0 extension of `Z_a` is `|x| Z_a(x)` off the origin. -/
theorem homExt_conformalField (u : E → F) (a : E) {x : E} (hx : x ≠ 0) :
    homExt (conformalField u a) x = ‖x‖ • conformalField u a x := by
  rw [homExt, conformalField_smul u a (inv_pos.mpr (norm_pos_iff.mpr hx)), inv_inv]

/-- `Z_a` is smooth off the origin. -/
theorem contDiffOn_conformalField {u : E → F} (hu : ContDiffOn ℝ ∞ (homExt u) ({0}ᶜ : Set E))
    (a : E) : ContDiffOn ℝ ∞ (conformalField u a) ({0}ᶜ : Set E) := by
  sorry

/-- Euler's relation in degree `-1`: the radial derivative of `Z_a` is `-Z_a`. -/
theorem fderiv_conformalField_apply_self {u : E → F}
    (hu : ContDiffOn ℝ ∞ (homExt u) ({0}ᶜ : Set E)) (a : E) {x : E} (hx : x ≠ 0) :
    fderiv ℝ (conformalField u a) x x = -conformalField u a x := by
  sorry

variable [FiniteDimensional ℝ E]

/-- On the sphere, `⟨∇g, ∇⟨ξ, a⟩⟩ = D(homExt g)(ξ) a` for a scalar `g`. -/
theorem gradInner_homExt_inner_right {g : E → ℝ} (hg : ContDiffOn ℝ ∞ (homExt g) ({0}ᶜ : Set E))
    (a : E) {ξ : E} (hξ : ξ ∈ sphere (0 : E) 1) :
    gradInner (homExt g) (homExt (fun x => (⟪x, a⟫ : ℝ))) ξ = fderiv ℝ (homExt g) ξ a := by
  sorry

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
