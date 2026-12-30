module

public import HarmonicMap.SixSphere.SelfSignedLaw
public import HarmonicMap.SixSphere.SelfGapEven
import Mathlib.Tactic.Ring

/-!
# The even gaps in the signed height measure

III.2D.1, `main.tex` lines 11526–11620. Removing the probability
density leaves the weight of the centered interval inequality.
The shift in the exponent accounts for two powers of squared radius.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Translate even power weights from the height law to the interval. -/
theorem self_gap_height_weight (a : 𝔼) (ha : ‖a‖ = 1) (m n : ℕ) (g : ℝ → ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, t ^ (2 * m) * (1 - t ^ 2) ^ n * g t ∂ν) =
      (15 / 16 : ℝ) * ∫ t in (-1 : ℝ)..1, t ^ (2 * m) * (1 - t ^ 2) ^ (n + 2) * g t := by
  intro ν
  unfold ν
  rw [self_signed_law a ha, self_signed_density]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [pow_add]
  ring

/-- Gap in the height measure after centering at M. In (AX6) take m = 0,
and in (Ax) take m = 1. -/
theorem self_gap_height (a : 𝔼) (ha : ‖a‖ = 1) (m n : ℕ) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hD : ContinuousOn (fun t => t ^ (2 * m) * (1 - t ^ 2) ^ (n + 2) * D t ^ 2) (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, t ≠ 0 → HasDerivAt f (D t / (1 - t ^ 2)) t)
    (M : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let w := fun t : ℝ => t ^ (2 * m) * (1 - t ^ 2) ^ n
    (∫ t, w t * (f t - M) ∂ν) = 0 →
      4 * ((n : ℝ) + 2) * (∫ t, w t * (f t - M) ^ 2 ∂ν) ≤ ∫ t, w t * D t ^ 2 ∂ν := by
  intro ν w hm
  have hz := (self_gap_height_weight a ha m n (fun t => f t - M)).symm.trans hm
  have hg := self_gap_even_centered m (n + 2) (hf.sub continuousOn_const)
    (fun t ht => congrArg (· - M) (he t ht))
    ((mul_eq_zero.mp hz).resolve_left (by norm_num)) hD
    (fun t ht h => (hd t ht h).sub_const M)
  have hh := mul_le_mul_of_nonneg_left hg (by norm_num : (0 : ℝ) ≤ 15 / 16)
  unfold w ν
  rw [self_gap_height_weight a ha m n (fun t => (f t - M) ^ 2),
    self_gap_height_weight a ha m n (fun t => D t ^ 2), mul_left_comm]
  rw [← intervalIntegral.integral_const_mul]
  simpa only [Pi.sub_apply, mul_assoc, Nat.cast_add, Nat.cast_ofNat] using hh

end HarmonicMap
