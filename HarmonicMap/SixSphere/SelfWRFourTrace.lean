module

public import HarmonicMap.SixSphere.SelfGapMean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The even trace estimate in (WR4)

III.4B, `main.tex` lines 14360–14369. The change of center in
(AX6) controls the mean of the residual orthogonal to the radius.
A square completion then bounds the full even trace.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- A vanishing radius moment controls the ordinary mean and the translated norm. -/
theorem self_wr_four_trace (a : 𝔼) (ha : ‖a‖ = 1) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Icc (-1) 1)) (h₀ : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let r := fun t : ℝ => Real.sqrt (1 - t ^ 2)
    (∫ t, r t * h t ∂ν) = 0 →
      (∫ t, h t ∂ν) ^ 2 ≤ 0.012 * (∫ t, h t ^ 2 ∂ν) ∧
      (∫ t, (h₀ + h t) ^ 2 ∂ν) ≤ 1.04 * (∫ t, h t ^ 2 ∂ν) + 1.30 * h₀ ^ 2 := by
  intro ν r hr
  have : IsProbabilityMeasure ν := (self_angular_zonal a ha).1
  let m := ∫ t, h t ∂ν
  let H := ∫ t, h t ^ 2 ∂ν
  have ih : Integrable h ν := self_pair_integrable a ha hh
  have ih₂ : Integrable (fun t => h t ^ 2) ν := self_pair_integrable a ha (hh.pow 2)
  have shift (c : ℝ) : (∫ t, (h t - c) ^ 2 ∂ν) = H - 2 * c * m + c ^ 2 := by
    have hi : Integrable (fun t => h t ^ 2 - 2 * c * h t) ν := ih₂.sub (ih.const_mul _)
    simp_rw [show ∀ t, (h t - c) ^ 2 = h t ^ 2 - 2 * c * h t + c ^ 2 by intro t; ring]
    rw [integral_add hi (integrable_const _), integral_sub ih₂ (ih.const_mul _),
      integral_const_mul, integral_const, probReal_univ, one_smul]
  have hm : m ^ 2 ≤ 0.012 * H := by
    have hg : 0.988 * (∫ t, (h t - (∫ z, r z * h z ∂ν) / (75 * Real.pi / 256)) ^ 2 ∂ν) ≤
        ∫ t, (h t - m) ^ 2 ∂ν := (self_gap_mean a ha hh m 0).1
    rw [hr, zero_div, shift, shift] at hg
    linarith only [hg]
  refine ⟨hm, ?_⟩
  simp_rw [show ∀ t, h₀ + h t = h t - -h₀ by intro t; ring]
  rw [shift]
  change H - 2 * -h₀ * m + (-h₀) ^ 2 ≤ 1.04 * H + 1.30 * h₀ ^ 2
  linarith only [hm, sq_nonneg (3 * h₀ - 10 * m)]

end HarmonicMap
