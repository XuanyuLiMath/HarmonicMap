module

public import HarmonicMap.SixSphere.SelfGapRadius
import Mathlib.Tactic.Linarith

/-!
# Combining the two even radial estimates

III.2D.1, (AX6), `main.tex` lines 11567–11586. The two moments have
positive coefficients. Their affine combination also dominates the
radius weight on the support of the signed height law.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The final two comparisons in (AX6) follow from the two individual gaps. -/
theorem self_gap_ax_six (a : 𝔼) (ha : ‖a‖ = 1) {g D : ℝ → ℝ}
    (hg : ContinuousOn g (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    {B : ℝ} (hb : 6.3536 ≤ B) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let r := fun t => Real.sqrt (s t)
    8 * 0.988 * (∫ t, g t ^ 2 ∂ν) ≤ (∫ t, D t ^ 2 ∂ν) →
    11.856 * (∫ t, s t * g t ^ 2 ∂ν) ≤ (∫ t, s t * D t ^ 2 ∂ν) →
    (∫ t, (50.2 + 13.5 * s t) * g t ^ 2 ∂ν) ≤ (∫ t, (B + 1.14 * s t) * D t ^ 2 ∂ν) ∧
      63.7 * (∫ t, r t * g t ^ 2 ∂ν) ≤ ∫ t, (50.2 + 13.5 * s t) * g t ^ 2 ∂ν := by
  intro ν s r h₀ h₁
  have cs : ContinuousOn s (Icc (-1) 1) := continuousOn_const.sub (continuousOn_id.pow 2)
  have hr : ∀ᵐ t ∂ν, r t ^ 2 = s t := (self_gap_radius a ha).2.2
  have split (c d : ℝ) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc (-1) 1)) :
      (∫ t, (c + d * s t) * f t ^ 2 ∂ν) =
        c * (∫ t, f t ^ 2 ∂ν) + d * (∫ t, s t * f t ^ 2 ∂ν) := by
    have hi : Integrable (fun t => f t ^ 2) ν := self_pair_integrable a ha (hf.pow 2)
    have hj : Integrable (fun t => s t * f t ^ 2) ν :=
      self_pair_integrable a ha (cs.mul (hf.pow 2))
    simp_rw [add_mul, mul_assoc]
    rw [integral_add (hi.const_mul c) (hj.const_mul d), integral_const_mul, integral_const_mul]
  constructor
  · rw [split 50.2 13.5 hg, split B 1.14 hD]
    have hg₀ : 0 ≤ ∫ t, g t ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have hD₀ : 0 ≤ ∫ t, D t ^ 2 ∂ν := integral_nonneg fun _ => sq_nonneg _
    have hg₁ : 0 ≤ ∫ t, s t * g t ^ 2 ∂ν := by
      apply integral_nonneg_of_ae
      filter_upwards [hr] with t ht
      exact mul_nonneg (ht ▸ sq_nonneg (r t)) (sq_nonneg _)
    linarith only [h₀, h₁, hg₀, hg₁, mul_le_mul_of_nonneg_right hb hD₀]
  · have hi : Integrable (fun t => r t * g t ^ 2) ν :=
      self_pair_integrable a ha (cs.sqrt.mul (hg.pow 2))
    have hj : Integrable (fun t => (50.2 + 13.5 * s t) * g t ^ 2) ν :=
      self_pair_integrable a ha
        ((continuousOn_const.add (continuousOn_const.mul cs)).mul (hg.pow 2))
    rw [← integral_const_mul]
    refine integral_mono_ae (hi.const_mul _) hj ?_
    filter_upwards [hr] with t ht
    have hl : r t ≤ 1 := by
      change r t ^ 2 = 1 - t ^ 2 at ht
      nlinarith only [ht, sq_nonneg t, sq_nonneg (r t - 1)]
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    linarith only [ht, hl, sq_nonneg (r t - 1)]

end HarmonicMap
