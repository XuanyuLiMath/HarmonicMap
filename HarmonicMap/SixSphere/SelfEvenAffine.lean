module

public import HarmonicMap.SixSphere.SelfAngularAffine
import HarmonicMap.SixSphere.SelfPairIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The affine projection and radius error coefficient

III.2D.2, `main.tex` lines 11619–11653. The ordinary affine projection
preserves the mean and the centered squared height moment. Together
these determine the moment weighted by squared radius.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The squared radius moment and the two orthogonality relations of the affine projection. -/
theorem self_even_affine (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let q := fun t : ℝ => t ^ 2 - 1 / 7
    let m := ∫ t, f t ∂ν
    let b := 14 * ∫ t, q t * f t ∂ν
    let P := fun t => m + (21 / 8 * q t) * b
    (∫ t, s t * f t ∂ν) = 6 * m / 7 - b / 14 ∧
      (∫ t, f t - P t ∂ν) = 0 ∧ (∫ t, q t * (f t - P t) ∂ν) = 0 := by
  intro ν s q m b P
  obtain ⟨hp, iq, iqq, hq, hqq⟩ := self_angular_zonal a ha
  have : IsProbabilityMeasure ν := hp
  have cq : ContinuousOn q (Icc (-1) 1) := (continuousOn_id.pow 2).sub continuousOn_const
  have iu : Integrable f ν := self_pair_integrable a ha hf
  have iqu : Integrable (fun t => q t * f t) ν := self_pair_integrable a ha (cq.mul hf)
  obtain ⟨h₀, h₁, -⟩ := self_angular_projection (ν := ν) q iq iqq hq hqq f iu iqu
  refine ⟨?_, h₀, h₁⟩
  have hs (t : ℝ) : s t * f t = 6 / 7 * f t - q t * f t := by
    unfold s q
    ring
  simp_rw [hs]
  rw [integral_sub (iu.const_mul (6 / 7 : ℝ)) iqu, integral_const_mul]
  unfold m b
  ring

/-- The numerical coefficient controlling the error in (2D.3). -/
theorem self_even_error_bound :
    1 - 59 / 50 * (75 * Real.pi / 256) ^ 2 ≤ (0.0005 : ℝ) := by
  have h : (3.141592 : ℝ) ≤ Real.pi := Real.pi_gt_d6.le
  linarith only [pow_le_pow_left₀ (by norm_num) h 2]

end HarmonicMap
