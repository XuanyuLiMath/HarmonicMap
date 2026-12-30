module

public import HarmonicMap.SixSphere.SelfStrongProduct
import HarmonicMap.SixSphere.CurrentBrackets
import Mathlib.Tactic.Ring

/-!
# Differentiating the weak trial field

III.4C.1, `main.tex` lines 14575–14581. For the pairing with du,
differentiate the height multiplier while keeping Tξ fixed in the
resulting scalar component of u.
-/

open Metric
open scoped ContDiff RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))

/-- Smoothness, transverse derivative and gradient pairing for the multiplier in (XY1). -/
theorem self_xy_one_derivative {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (a : 𝔼) (ha : ‖a‖ = 1) (T : 𝔼 →L[ℝ] 𝔼) (j : 𝔼) (hj : ⟪a, j⟫ = (0 : ℝ))
    {ξ : 𝔼} (hξ : ξ ∈ sphere 0 1) :
    let z := fun ξ : 𝔼 => (⟪ξ, a⟫ : ℝ)
    let k := fun ξ => 1 + 0.1 * z ξ ^ 2
    let v := fun ξ => k ξ • T ξ
    ContDiffOn ℝ ∞ (homExt v) {0}ᶜ ∧
      conformalField v j ξ = k ξ • T j - ((1 + 0.3 * z ξ ^ 2) * ⟪ξ, j⟫) • T ξ ∧
      gradInner (homExt u) (homExt v) ξ =
        k ξ * gradInner (homExt u) (homExt (fun y => T y)) ξ +
          0.2 * z ξ * ⟪conformalField u a ξ, T ξ⟫ := by
  intro z k v
  obtain ⟨hk, hg⟩ := self_trial_gradient a ha 0.1
  refine ⟨hk.smul (contDiffOn_homExt_clm T), ?_, ?_⟩
  · have hd : conformalField v j ξ =
        k ξ • T j - ((k ξ + 2 * 0.1 * z ξ ^ 2) * ⟪ξ, j⟫) • T ξ :=
      self_strong_direction a j ha hj T 0.1 hξ
    have hc : k ξ + 2 * 0.1 * z ξ ^ 2 = 1 + 0.3 * z ξ ^ 2 := by
      unfold k
      ring
    rw [hd, hc]
  · have dk := hasFDerivAt_homExt_sphere (d := 6) (g := k) hk hξ
    have dT := hasFDerivAt_homExt_sphere (d := 6) (contDiffOn_homExt_clm T) hξ
    have dv (w : 𝔼) : fderiv ℝ (homExt v) ξ w =
        k ξ • fderiv ℝ (homExt (fun y => T y)) ξ w + fderiv ℝ (homExt k) ξ w • T ξ := by
      refine (congrArg (fun D => D w) (dk.fun_smul dT).fderiv).trans ?_
      simp only [homExt_apply_sphere k hξ, homExt_apply_sphere (fun y => T y) hξ,
        add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
    have dz (w : 𝔼) : fderiv ℝ (homExt k) ξ w =
        2 * 0.1 * z ξ * fderiv ℝ (homExt z) ξ w := (hg ξ hξ).1 w
    let g := fun y => (⟪u y, T ξ⟫ : ℝ)
    have h₀ : ContDiffOn ℝ ∞ (homExt fun _ : 𝔼 => T ξ) {0}ᶜ := contDiffOn_const
    have h₁ : ContDiffOn ℝ ∞ (homExt g) {0}ᶜ := hu.contDiffOn.inner ℝ h₀
    have h : ⟪conformalField u a ξ, T ξ⟫ = gradInner (homExt g) (homExt z) ξ := by
      unfold z g
      rw [gradInner_homExt_inner_right h₁ a hξ, fderiv_homExt_inner hu.contDiffOn h₀ hξ,
        conformalField_const, inner_zero_right, add_zero]
    rw [h]
    unfold g
    simp only [gradInner, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [dv, dz, fderiv_homExt_inner hu.contDiffOn h₀ hξ, conformalField_const,
      inner_zero_right, add_zero, inner_add_right, real_inner_smul_right,
      real_inner_smul_right, Real.inner_apply]
    unfold conformalField
    ring

end HarmonicMap
