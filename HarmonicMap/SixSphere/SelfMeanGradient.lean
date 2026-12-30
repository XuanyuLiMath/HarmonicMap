module

public import HarmonicMap.SixSphere.SelfTrialGradient
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Ring

/-!
# Derivatives of the weak mean correction

III.2B.1, `main.tex` lines 10830–10860 and 10903–10916. The weak
field uses a constant plus a multiple of the degree-two profile.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- The two gradient terms in the cost and the height pairing. -/
theorem self_mean_gradient (a : 𝔼) (ha : ‖a‖ = 1) (h K : ℝ) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let w := fun ξ => h + (z ξ ^ 2 - 1 / 7) * K
    ContDiffOn ℝ ∞ (homExt w) {0}ᶜ ∧ ∀ ξ ∈ sphere (0 : 𝔼) 1,
      (∀ v, fderiv ℝ (homExt w) ξ v = 2 * K * z ξ * fderiv ℝ (homExt z) ξ v) ∧
      gradNormSq (homExt w) ξ = 4 * K ^ 2 * z ξ ^ 2 * (1 - z ξ ^ 2) ∧
      gradInner (homExt z) (homExt w) ξ = 2 * K * z ξ * (1 - z ξ ^ 2) := by
  intro z w
  have cz := contDiffOn_homExt_inner_left a
  refine ⟨contDiffOn_const.add (((cz.pow 2).sub contDiffOn_const).mul contDiffOn_const),
    fun ξ hξ => ?_⟩
  let k := fun x => 1 + K * z x ^ 2
  have hw : homExt w = fun x => homExt k x + (h - K / 7 - 1) := by
    funext x
    simp only [homExt, w, k]
    ring
  have hd : fderiv ℝ (homExt w) ξ = fderiv ℝ (homExt k) ξ := by rw [hw, fderiv_add_const]
  obtain ⟨dk, nk⟩ := (self_trial_gradient a ha K).2 ξ hξ
  have dw (v : 𝔼) : fderiv ℝ (homExt w) ξ v =
      2 * K * z ξ * fderiv ℝ (homExt z) ξ v := by rw [hd]; exact dk v
  refine ⟨dw, ?_, ?_⟩
  · unfold gradNormSq
    rw [hd]
    exact nk
  · have he : (fun x : 𝔼 => innerSL ℝ a x) = z := by
      funext x
      rw [innerSL_apply_apply, real_inner_comm]
    have h₁ := conformalField_clm (d := 6) (innerSL ℝ a) a hξ
    rw [conformalField, he, innerSL_apply_apply, innerSL_apply_apply,
      real_inner_self_eq_norm_sq, ha, real_inner_comm ξ a, smul_eq_mul] at h₁
    have hz : gradInner (homExt z) (homExt z) ξ = 1 - z ξ ^ 2 := by
      rw [gradInner_homExt_inner_right cz a hξ]
      simpa only [z, pow_two, one_mul] using h₁
    rw [← hz]
    simp only [gradInner, dw, Real.inner_apply, mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

end HarmonicMap
