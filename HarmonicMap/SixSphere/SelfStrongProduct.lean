module

public import HarmonicMap.SixSphere.SelfTrialGradient
import HarmonicMap.SixSphere.CurrentBrackets
import HarmonicMap.Sphere.OddTestFunction
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Differentiating the projection multiplier of the strong correction

III.2B.1, `main.tex` lines 10943–10988. The term with the derivative
of the multiplier can be computed directly in ambient coordinates.
-/

open MeasureTheory Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Product derivative with a linear height as the multiplier. -/
theorem self_strong_product {u v : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (hv : ContDiffOn ℝ ∞ (homExt v) {0}ᶜ) (c : 𝔼) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let f := fun x : 𝔼 => (⟪x, c⟫ : ℝ)
    gradInner (homExt v) (homExt fun x => f x • u x) ξ =
      f ξ * gradInner (homExt u) (homExt v) ξ + ⟪u ξ, conformalField v c ξ⟫ := by
  intro f
  have hf : ContDiffOn ℝ ∞ (homExt f) {0}ᶜ := contDiffOn_homExt_inner_left c
  have df := hasFDerivAt_homExt_sphere (d := 6) hf hξ
  have du := hasFDerivAt_homExt_sphere hu.contDiffOn hξ
  have ds (a : 𝔼) : fderiv ℝ (homExt fun x => f x • u x) ξ a =
      f ξ • conformalField u a ξ + fderiv ℝ (homExt f) ξ a • u ξ := by
    refine (congrArg (fun T => T a) (df.fun_smul du).fderiv).trans ?_
    simp only [homExt_apply_sphere f hξ, homExt_apply_sphere u hξ, add_apply,
      smul_apply, ContinuousLinearMap.smulRight_apply, conformalField]
  let g := fun x => (⟪v x, u ξ⟫ : ℝ)
  have h₀ : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 => u ξ) {0}ᶜ := contDiffOn_const
  have hg : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := hv.inner ℝ h₀
  have e : ⟪u ξ, conformalField v c ξ⟫ = gradInner (homExt g) (homExt f) ξ := by
    unfold f g
    rw [gradInner_homExt_inner_right hg c hξ, fderiv_homExt_inner hv h₀ hξ,
      conformalField_const, inner_zero_right, add_zero, real_inner_comm]
  rw [e]
  unfold g
  simp only [gradInner, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ds, fderiv_homExt_inner hv h₀ hξ, conformalField_const, inner_zero_right, add_zero,
    inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_comm (conformalField u _ ξ), Real.inner_apply]
  unfold conformalField
  ring

/-- Differentiating k times the matched map in a strong direction. -/
theorem self_strong_direction (a c : 𝔼) (ha : ‖a‖ = 1) (hc : ⟪a, c⟫ = (0 : ℝ))
    (T : 𝔼 →L[ℝ] 𝔼) (b₀ : ℝ) {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun x : 𝔼 => (⟪x, a⟫ : ℝ)
    let f := fun x : 𝔼 => (⟪x, c⟫ : ℝ)
    let k := fun x => 1 + b₀ * z x ^ 2
    let v := fun x => k x • T x
    conformalField v c ξ =
      k ξ • T c - ((k ξ + 2 * b₀ * z ξ ^ 2) * f ξ) • T ξ := by
  intro z f k v
  obtain ⟨hk, hg⟩ := self_trial_gradient a ha b₀
  have hel : (fun x : 𝔼 => innerSL ℝ a x) = z := by
    funext x
    rw [innerSL_apply_apply, real_inner_comm]
  have hz : fderiv ℝ (homExt z) ξ c = -(f ξ * z ξ) := by
    have hi := conformalField_clm (d := 6) (innerSL ℝ a) c hξ
    rw [conformalField, hel, innerSL_apply_apply, innerSL_apply_apply,
      hc, real_inner_comm ξ a, smul_eq_mul, zero_sub] at hi
    exact hi
  have hd : fderiv ℝ (homExt k) ξ c = 2 * b₀ * z ξ * -(f ξ * z ξ) := by
    rw [← hz]
    exact (hg ξ hξ).1 c
  have h₁ := hasFDerivAt_homExt_sphere (d := 6) (g := k) hk hξ
  have h₂ := hasFDerivAt_homExt_sphere (d := 6) (contDiffOn_homExt_clm T) hξ
  have he : conformalField v c ξ =
      k ξ • conformalField (fun x => T x) c ξ + fderiv ℝ (homExt k) ξ c • T ξ := by
    refine (congrArg (fun D => D c) (h₁.fun_smul h₂).fderiv).trans ?_
    simp only [homExt_apply_sphere k hξ, homExt_apply_sphere (fun x => T x) hξ,
      add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, conformalField]
  rw [he, conformalField_clm T c hξ, hd]
  unfold f
  module

end HarmonicMap
