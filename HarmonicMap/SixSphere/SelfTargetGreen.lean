module

public import HarmonicMap.Link.ColumnForms
import HarmonicMap.Link.HomExtHessian
import Mathlib.Tactic.Ring

/-!
# Pointwise Green identity for a target rotation

III.2A.2, `main.tex` lines 10572–10599. Contract the differential of a weighted
target column against a linear map which vanishes along the polar axis.
-/

open Metric Finset
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

private theorem target_green_product {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (T : 𝔼 →L[ℝ] 𝔼) {p : 𝔼 → ℝ} (hp : ContDiffOn ℝ ∞ (homExt p) {0}ᶜ)
    {ξ : 𝔼} (hξ : ξ ∈ sphere (0 : 𝔼) 1) :
    let e := EuclideanSpace.basisFun (Fin (6 + 1)) ℝ
    gradInner (homExt T) (homExt fun x => p x • u x) ξ =
      p ξ * (∑ i, ⟪conformalField u (e i) ξ, T (e i)⟫) +
      fderiv ℝ (homExt p) ξ (T.adjoint (u ξ)) := by
  intro e
  let g := fun x => p x • u x
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := hp.smul hu.contDiffOn
  have hgT : gradInner (homExt T) (homExt g) ξ =
      ∑ i, ⟪conformalField g (e i) ξ, T (e i)⟫ := by
    rw [gradInner_comm]
    simpa only [e, EuclideanSpace.basisFun_apply, gradInner, conformalField] using
      sum_inner_conformalField_clm hg T hξ
  have he : T.adjoint (u ξ) = ∑ i, ⟪u ξ, T (e i)⟫ • e i := by
    rw [← e.sum_repr' (T.adjoint (u ξ))]
    refine sum_congr rfl fun i _ => ?_
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]
  rw [hgT, he, map_sum, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  unfold g
  rw [conformalField, fderiv_homExt_smul_field hp hu.contDiffOn
    (ne_of_mem_sphere hξ one_ne_zero), homExt_apply_sphere _ hξ, homExt_apply_sphere _ hξ,
    inner_add_left, real_inner_smul_left, real_inner_smul_left, map_smul, smul_eq_mul,
    conformalField]
  ring

/-- The Green integrand for a weighted target column, expressed through the current. -/
theorem self_target_green {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u) (a b : 𝔼)
    (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0) (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let y := fun x => (⟪u x, b⟫ : ℝ)
    let τ := (⟪u ξ, T ξ⟫ : ℝ)
    let g := fun x => (ψ (z x) * y x) • u x
    gradInner (homExt T) (homExt g) ξ =
      ψ (z ξ) * currentPairing u (fun _ => b) T ξ +
      2 * ψ (z ξ) * ⟪conformalField u (T.adjoint (u ξ)) ξ, b⟫ -
      z ξ * deriv ψ (z ξ) * y ξ * τ := by
  intro z y τ g
  let e := EuclideanSpace.basisFun (Fin (6 + 1)) ℝ
  let v := T.adjoint (u ξ)
  have hz : z = fun x => innerSL ℝ a x := by
    funext x
    exact real_inner_comm a x
  have hzC : ContDiffOn ℝ ∞ (homExt z) {0}ᶜ := by
    rw [hz]
    exact contDiffOn_homExt_clm (innerSL ℝ a)
  have hyC : ContDiffOn ℝ ∞ (homExt y) {0}ᶜ := hu.contDiffOn.inner ℝ contDiffOn_const
  have hp : ContDiffOn ℝ ∞ (homExt fun x => ψ (z x) * y x) {0}ᶜ :=
    (hψ.comp_contDiffOn hzC).mul hyC
  have dz : fderiv ℝ (homExt z) ξ v = -(z ξ * τ) := by
    change conformalField z (T.adjoint (u ξ)) ξ = _
    rw [hz, conformalField_clm _ _ hξ, smul_eq_mul, innerSL_apply_apply,
      innerSL_apply_apply, ContinuousLinearMap.adjoint_inner_right, hT, inner_zero_left,
      ContinuousLinearMap.adjoint_inner_right, real_inner_comm (u ξ)]
    simp only [τ, innerSL_apply_apply]
    ring
  have dy : fderiv ℝ (homExt y) ξ v = ⟪conformalField u v ξ, b⟫ := by
    have h := hasFDerivAt_homExt_sphere hu.contDiffOn hξ
    refine (congrArg (fun A => A v) (h.inner ℝ (hasFDerivAt_const b ξ)).fderiv).trans ?_
    simp [conformalField]
  have dp : fderiv ℝ (homExt fun x => ψ (z x) * y x) ξ v =
      ψ (z ξ) * ⟪conformalField u v ξ, b⟫ - z ξ * deriv ψ (z ξ) * y ξ * τ := by
    have hd := (hψ.differentiable (by simp) (homExt z ξ)).hasDerivAt.comp_hasFDerivAt ξ
      (hasFDerivAt_homExt_sphere hzC hξ)
    refine (congrArg (fun A => A v) (hd.mul (hasFDerivAt_homExt_sphere hyC hξ)).fderiv).trans ?_
    simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul,
      homExt_apply_sphere _ hξ, dz, dy]
    ring
  have hc : currentPairing u (fun _ => b) T ξ =
      y ξ * (∑ i, ⟪conformalField u (e i) ξ, T (e i)⟫) - ⟪conformalField u v ξ, b⟫ := by
    rw [currentPairing_eq_sum_basis u (fun _ => b) T e ξ, show v = T.adjoint (u ξ) from rfl,
      conformalField_adjoint_eq_sum u T (u ξ) e ξ, sum_inner]
    simp only [real_inner_smul_left, sum_sub_distrib, ← mul_sum, y]
  unfold g
  rw [target_green_product hu T hp hξ, dp, hc]
  ring

end HarmonicMap
