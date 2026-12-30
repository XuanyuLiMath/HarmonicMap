module

public import HarmonicMap.SixSphere.SelfSeventhVariance
public import HarmonicMap.SixSphere.SelfShortVariance
import Mathlib.Probability.Moments.Variance

/-!
# Variance for the positive diagonal variation

In `main.tex` III.1.13, interpolate the estimates at radii `0.872` and
`0.90`. The weight on the latter is at least `13 / 28` for radii from
`0.885` to `0.90`. Beyond this interval the seventh comparison suffices.
-/

open MeasureTheory Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

private theorem z_variance_center (x : Fin 7 → ℝ) (r : ℝ) :
    ∃ c : ℝ, (∫ ξ, (firstLength x ξ ^ 2 - 2 * r * firstLength x ξ - c) ^ 2
      ∂(sphereMeasure 𝔼)) = lengthVariance x r := by
  let Y := fun ξ : sphere (0 : 𝔼) 1 => (firstLength x ξ - r) ^ 2
  have hY : Continuous Y := ((continuous_firstLength x).sub continuous_const).pow 2
  have h₂ : MemLp Y 2 (sphereMeasure 𝔼) :=
    (memLp_two_iff_integrable_sq hY.aestronglyMeasurable).mpr
      (integrable_sphere_of_continuous 6 _ (hY.pow 2))
  refine ⟨(∫ ξ, Y ξ ∂(sphereMeasure 𝔼)) - r ^ 2, ?_⟩
  have h : ProbabilityTheory.variance Y (sphereMeasure 𝔼) = lengthVariance x r :=
    ProbabilityTheory.variance_eq_sub h₂
  rw [← h, ProbabilityTheory.variance_eq_integral h₂.aemeasurable]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  unfold Y
  ring

/-- The variance bound used to estimate the mixed mean term in III.1.13. -/
theorem self_z_variance {x : Fin 7 → ℝ} (hx : ∀ i, 0 ≤ x i)
    (hsum : ∑ i, x i = 7) (hX : ∀ i, x i ≤ 1.89) (hd : spread x ≤ 0.30)
    (r : ℝ) (hr : 0.885 ≤ r) (hr' : r ≤ 1) :
    lengthVariance x r ≤ 0.0152 * spread x := by
  have hu := self_seventh_variance hx hsum (fun i => (hX i).trans (by norm_num))
    (hd.trans (by norm_num))
  have hd₀ := spread_nonneg x
  rcases le_total 0.90 r with h | h
  · exact (hu r h hr').trans (mul_le_mul_of_nonneg_right (by norm_num) hd₀)
  have hl := (self_short_variance hx hsum (fun i => (hX i).trans (by norm_num))
    (hd.trans (by norm_num))).2.2.1 0.872 le_rfl (by norm_num)
  let θ := (1000 * r - 872) / 28
  have hθ : 13 / 28 ≤ θ := by unfold θ; linarith only [hr]
  have hθ₀ : 0 ≤ θ := by linarith only [hθ]
  have hθ₁ : θ ≤ 1 := by unfold θ; linarith only [h]
  have he : r = (1 - θ) * 0.872 + θ * 0.90 := by unfold θ; ring
  obtain ⟨c₀, hc₀⟩ := z_variance_center x 0.872
  obtain ⟨c₁, hc₁⟩ := z_variance_center x 0.90
  have hi := lengthVariance_le_interpolate x (c0 := c₀) (c1 := c₁) hθ₀ hθ₁ he
  rw [hc₀, hc₁] at hi
  linarith only [hi, mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hθ₁),
    mul_le_mul_of_nonneg_left (hu 0.90 le_rfl (by norm_num)) hθ₀,
    mul_le_mul_of_nonneg_right hθ hd₀, hd₀]

end HarmonicMap
