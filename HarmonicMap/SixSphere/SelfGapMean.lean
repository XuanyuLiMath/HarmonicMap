module

public import HarmonicMap.SixSphere.SelfGapRadius
public import HarmonicMap.SixSphere.SelfGapVariance
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The common mean in (AX6)

III.2D.1, `main.tex` lines 11567–11586. Use the first moment of the
radius for the common mean. For the second estimate, multiplication
by the radius transfers the problem to the original measure.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem mean_loss {x y : ℝ} (hx : 0 ≤ x)
    (h : (75 * Real.pi / 256) ^ 2 * x ≤ 6 / 7 * y) : 0.988 * x ≤ y := by
  have hπ : (6 : ℝ) / 7 * 0.988 ≤ (75 * Real.pi / 256) ^ 2 := by
    have hm : (75 : ℝ) * 3.141592 / 256 ≤ 75 * Real.pi / 256 := by
      linarith only [Real.pi_gt_d6]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hm 2)
  linarith only [h, mul_le_mul_of_nonneg_right hπ hx]

/-- Replacing either center by the radius-weighted mean retains at least .988
of the variance bound. No parity is needed for this step. -/
theorem self_gap_mean (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (c d : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    let M := (∫ t, r t * f t ∂ν) / (75 * Real.pi / 256)
    0.988 * (∫ t, (f t - M) ^ 2 ∂ν) ≤ (∫ t, (f t - c) ^ 2 ∂ν) ∧
      0.988 * (∫ t, (1 - t ^ 2) * (f t - M) ^ 2 ∂ν) ≤
        ∫ t, (1 - t ^ 2) * (f t - d) ^ 2 ∂ν := by
  intro ν r M
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  obtain ⟨hr, hs, he⟩ := self_gap_radius a ha
  have cr : ContinuousOn r (Icc (-1) 1) :=
    (continuousOn_const.sub (continuousOn_id.pow 2)).sqrt
  have hr₂ : MemLp r 2 ν := self_gap_mem a ha cr
  have hr₁ : Integrable r ν := self_pair_integrable a ha cr
  have hf₁ : Integrable (fun t => r t * f t) ν := self_pair_integrable a ha (cr.mul hf)
  have hM : (∫ t, r t * (f t - M) ∂ν) = 0 := by
    have hp : 75 * Real.pi / 256 ≠ 0 := by positivity
    simp_rw [mul_sub]
    rw [integral_sub hf₁ (hr₁.mul_const M), integral_mul_const, hr]
    unfold M
    rw [mul_div_cancel₀ _ hp, sub_self]
  have h₁ := self_gap_variance (self_gap_mem a ha hf) hr₂ c M hM
  have h₂ := self_gap_weighted (f := f) (w := fun _ => 1) (g := r) d M
    (self_gap_mem a ha (cr.mul (hf.sub continuousOn_const))) (memLp_const 1)
    hr₂ (by simpa only [one_mul] using hM)
  have h₀ : (∫ _ : ℝ, (1 : ℝ) ∂ν) = 1 := by simp
  have hw (u : ℝ) :
      (∫ t, r t ^ 2 * (f t - u) ^ 2 ∂ν) = ∫ t, (1 - t ^ 2) * (f t - u) ^ 2 ∂ν := by
    refine integral_congr_ae ?_
    filter_upwards [he] with t ht
    rw [ht]
  rw [hr, hs, h₀, one_mul] at h₁
  simp only [one_mul, one_pow] at h₂
  rw [hr, hs, h₀, mul_one] at h₂
  rw [← hw M, ← hw d]
  exact ⟨mean_loss (integral_nonneg fun _ => sq_nonneg _) h₁,
    mean_loss (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)) h₂⟩

end HarmonicMap
