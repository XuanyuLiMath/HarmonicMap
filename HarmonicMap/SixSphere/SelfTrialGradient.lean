module

public import HarmonicMap.Link.ColumnForms
import HarmonicMap.Sphere.OddTestFunction
import HarmonicMap.Sphere.EnergyProduct
import Mathlib.Tactic.Ring

/-!
# Gradient of the quadratic height multiplier

III.2A.4, `main.tex` lines 10730–10748. The derivative of k is a
multiple of the projected height derivative.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The multiplier is smooth, with its differential and squared gradient. -/
theorem self_trial_gradient (a : 𝔼) (ha : ‖a‖ = 1) (b₀ : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + b₀ * z ξ ^ 2
    ContDiffOn ℝ ∞ (homExt k) {0}ᶜ ∧ ∀ ξ ∈ sphere (0 : 𝔼) 1,
      (∀ v, fderiv ℝ (homExt k) ξ v = 2 * b₀ * z ξ * fderiv ℝ (homExt z) ξ v) ∧
      gradNormSq (homExt k) ξ = 4 * b₀ ^ 2 * z ξ ^ 2 * (1 - z ξ ^ 2) := by
  intro z k
  have cz := contDiffOn_homExt_inner_left a
  refine ⟨contDiffOn_const.add (contDiffOn_const.mul (cz.pow 2)), fun ξ hξ => ?_⟩
  have he : (fun x : 𝔼 => innerSL ℝ a x) = z := by
    funext x
    rw [innerSL_apply_apply, real_inner_comm]
  have h₁ := conformalField_clm (d := 6) (innerSL ℝ a) a hξ
  rw [conformalField, he, innerSL_apply_apply, innerSL_apply_apply,
    real_inner_self_eq_norm_sq, ha, real_inner_comm ξ a, smul_eq_mul] at h₁
  have hz : gradNormSq (homExt z) ξ = 1 - z ξ ^ 2 := by
    rw [← gradInner_self, gradInner_homExt_inner_right cz a hξ]
    simpa only [z, pow_two, one_mul] using h₁
  have dz := hasFDerivAt_homExt_sphere (d := 6) cz hξ
  have dk (v : 𝔼) : fderiv ℝ (homExt k) ξ v =
      2 * b₀ * z ξ * fderiv ℝ (homExt z) ξ v := by
    have hm := ((hasFDerivAt_const (1 : ℝ) ξ).add
      ((hasFDerivAt_const b₀ ξ).mul (dz.mul dz))).fderiv
    have hK : homExt k = (fun _ => (1 : ℝ)) + (fun _ => b₀) * (homExt z * homExt z) := by
      funext x
      exact congrArg (fun c => 1 + b₀ * c) (pow_two (homExt z x))
    rw [hK, hm]
    simp only [Pi.mul_apply, add_apply, zero_apply, smul_apply, smul_eq_mul,
      homExt_apply_sphere (d := 6) _ hξ, z]
    ring
  refine ⟨dk, ?_⟩
  calc
    gradNormSq (homExt k) ξ = (2 * b₀ * z ξ) ^ 2 * gradNormSq (homExt z) ξ := by
      simp only [gradNormSq, dk, Real.norm_eq_abs, sq_abs, mul_pow, Finset.mul_sum]
    _ = _ := by rw [hz]; ring

end HarmonicMap
