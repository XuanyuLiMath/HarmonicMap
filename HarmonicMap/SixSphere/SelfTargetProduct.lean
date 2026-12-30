module

public import HarmonicMap.Defs.Link
public import HarmonicMap.Defs.ConformalField
import HarmonicMap.Link.ColumnForms
import Mathlib.Tactic.Ring

/-!
# The height derivative of the target product

III.2A.2, `main.tex` lines 10572–10599. For a profile given by the cube
of the radius times a smooth function of height, use the unnormalized
linear projection in the product rule. This includes the two poles.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- Pointwise derivative and divergence term for the target rotation test. -/
theorem self_target_product {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (a b : 𝔼) (ha : ‖a‖ = 1) (T : 𝔼 →L[ℝ] 𝔼) (hT : T a = 0)
    (w : ℝ → ℝ) (hw : ContDiff ℝ ∞ w) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun x => (⟪x, a⟫ : ℝ)
    let τ := fun x => (⟪u x, T x⟫ : ℝ)
    let y := fun x => (⟪u x, b⟫ : ℝ)
    let g := fun x => z x * w (z x) * τ x * y x
    let t := z ξ
    fderiv ℝ (homExt g) ξ a - 6 * t * g ξ =
      t * w t * (τ ξ * ⟪conformalField u a ξ, b⟫ + y ξ * ⟪conformalField u a ξ, T ξ⟫) +
        ((1 - 8 * t ^ 2) * w t + (1 - t ^ 2) * t * deriv w t) * τ ξ * y ξ := by
  intro z τ y g t
  have hz : ContDiffOn ℝ ∞ z {0}ᶜ := (contDiff_id.inner ℝ contDiff_const).contDiffOn
  have dz := hasFDerivAt_homExt_sphere (d := 6) (contDiffOn_homExt_of_contDiffOn hz) hξ
  have dw := ((hw.differentiable (by simp)) (homExt z ξ)).hasDerivAt.comp_hasFDerivAt ξ dz
  have du := hasFDerivAt_homExt_sphere hu.contDiffOn hξ
  have dT := hasFDerivAt_homExt_sphere (contDiffOn_homExt_clm (d := 6) T) hξ
  have dτ := du.inner ℝ dT
  have dy := du.inner ℝ (hasFDerivAt_const b ξ)
  have hz' : fderiv ℝ (homExt z) ξ a = 1 - z ξ ^ 2 := by
    have he : (fun x : 𝔼 => innerSL ℝ a x) = z := by
      funext x
      rw [innerSL_apply_apply, real_inner_comm]
    have h := conformalField_clm (d := 6) (innerSL ℝ a) a hξ
    rw [conformalField, he, innerSL_apply_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
      ha, one_pow, smul_eq_mul, real_inner_comm ξ a] at h
    simpa only [z, pow_two] using h
  have hT' : fderiv ℝ (homExt fun x => T x) ξ a = 0 - z ξ • T ξ := by
    simpa only [conformalField, hT, z] using conformalField_clm (d := 6) T a hξ
  have hg := (((dz.mul dw).mul dτ).mul dy).fderiv
  refine (congrArg (fun D => D a - 6 * t * g ξ) hg).trans ?_
  simp only [Pi.mul_apply, Function.comp_apply, add_apply, smul_apply, smul_eq_mul,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, fderivInnerCLM_apply,
    zero_apply, homExt_apply_sphere (d := 6) _ hξ, hz', hT', inner_sub_right,
    inner_zero_right, real_inner_smul_right]
  unfold g t τ y conformalField
  ring

end HarmonicMap
