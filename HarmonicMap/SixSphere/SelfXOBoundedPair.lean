module

public import HarmonicMap.SixSphere.SelfXOCauchy
public import HarmonicMap.SixSphere.SelfPairIntegral
import HarmonicMap.SixSphere.SelfAngularPoles
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairings with a bounded height multiplier

III.4D.2, `main.tex` lines 14941–14964. The scalar and vector
pairings in (XO) use Cauchy in the signed height law. The multiplier
bound is needed only on the closed height interval.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin (6 + 1))
local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The product of the two scalar norms controls the height pairing. -/
theorem self_xo_scalar_pair (a : 𝔼) (ha : ‖a‖ = 1) {g w : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (hw : ContinuousOn w (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    |∫ t, g t * w t ∂ν| ≤ Real.sqrt (∫ t, g t ^ 2 ∂ν) * Real.sqrt (∫ t, w t ^ 2 ∂ν) := by
  intro ν
  have ig : Integrable (fun t => g t ^ 2) ν := self_pair_integrable a ha (hg.pow 2)
  have iw : Integrable (fun t => w t ^ 2) ν := self_pair_integrable a ha (hw.pow 2)
  have ip : Integrable (fun t => g t * w t) ν := self_pair_integrable a ha (hg.mul hw)
  have h₁ : 0 ≤ ∫ t, g t ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have h₂ : 0 ≤ ∫ t, w t ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₂]
  exact self_xo_cauchy ig iw ip (ae_of_all _ fun t =>
    ⟨sq_nonneg _, sq_nonneg _, (mul_pow (g t) (w t) 2).le⟩)

/-- A bounded multiplier and a fixed vector in the strong angular pairing of (XO). -/
theorem self_xo_bounded_pair (a : 𝔼) (ha : ‖a‖ = 1) {g w : ℝ → ℝ} {F : ℝ → 𝔽}
    (hg : ContinuousOn g (Icc (-1) 1)) (hw : ContinuousOn w (Icc (-1) 1))
    (hf : ContinuousOn F (Icc (-1) 1)) (j : 𝔽) {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ t ∈ Icc (-1 : ℝ) 1, |w t| ≤ K) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    |∫ t, g t * w t * ⟪F t, j⟫ ∂ν| ≤
      Real.sqrt (∫ t, g t ^ 2 ∂ν) * K * Real.sqrt (∫ t, ‖F t‖ ^ 2 ∂ν) * ‖j‖ := by
  intro ν
  have ig : Integrable (fun t => g t ^ 2) ν := self_pair_integrable a ha (hg.pow 2)
  have iF : Integrable (fun t => ‖F t‖ ^ 2) ν := self_pair_integrable a ha (hf.norm.pow 2)
  have ip : Integrable (fun t => g t * w t * ⟪F t, j⟫) ν :=
    self_pair_integrable a ha ((hg.mul hw).mul (hf.inner continuousOn_const))
  have hs : (∫ t, g t * w t * ⟪F t, j⟫ ∂ν) ^ 2 ≤
      (∫ t, g t ^ 2 ∂ν) * ∫ t, (K * ‖j‖) ^ 2 * ‖F t‖ ^ 2 ∂ν := by
    refine self_xo_cauchy ig (iF.const_mul _) ip ?_
    filter_upwards [(self_angular_poles a ha).1] with t ht
    have ht' : t ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith only [ht], by nlinarith only [ht]⟩
    refine ⟨sq_nonneg _, mul_nonneg (sq_nonneg _) (sq_nonneg _), ?_⟩
    have h := mul_le_mul (hb t ht') (abs_real_inner_le_norm (F t) j) (abs_nonneg _) hk
    rw [← abs_mul] at h
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at h₂
    rw [mul_assoc, mul_pow]
    exact (mul_le_mul_of_nonneg_left h₂ (sq_nonneg (g t))).trans_eq (by ring)
  have h₁ : 0 ≤ ∫ t, g t ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  have h₂ : 0 ≤ ∫ t, ‖F t‖ ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow, mul_pow, mul_pow, Real.sq_sqrt h₁, Real.sq_sqrt h₂]
  rw [integral_const_mul] at hs
  exact hs.trans_eq (by ring)

end HarmonicMap
