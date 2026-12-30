module

public import HarmonicMap.SixSphere.SelfFOData
public import HarmonicMap.SixSphere.SelfFOSeries
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The odd round and radial sums

III.5D.4 of `main.tex`. The spectral surplus covers the small-g loss
in (4D.3). Retain the exact constant 6.3536 on the derivative remainder.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The coefficient part of (FO3) for an odd profile orthogonal to height. -/
theorem self_fo_charge (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    {g τ p A χ : ℝ} (hg : 0 ≤ g) (hτ : τ ≤ g) (hp : p ^ 2 ≤ 1)
    (hA : g + 0.05 + 0.075 * p ^ 2 ≤ A) (hχ : 2.6 * χ ≤ selfXOQ g + 0.27) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let F := selfZonalCoeff ν f
    let S := ∫ t, f t ^ 2 ∂ν
    let W := fun i => selfFOWeight (2 * i + 3) * F (2 * i + 3) ^ 2
    let U := (∫ t, D t ^ 2 ∂ν) - (∫ t, (8 + 8 * s t) * f t ^ 2 ∂ν)
    (∫ t, t * f t ∂ν) = 0 →
    Summable W ∧ (2.522 + 2.6 * χ + selfFOH g) * S + (0.84 + 0.38 * τ) * F 3 ^ 2 ≤
      (10.59 - 5.76 * p ^ 2) * (∫ t, s t * f t ^ 2 ∂ν) + 6.3536 * U + A * ∑' i, W i := by
  intro ν s F S W U h₀
  obtain ⟨hf₁, hs, ht, hw, hw'⟩ := self_fo_data a ha hf hD he hd h₀
  have hu := self_zonal_odd_remainder a ha hf hD he hd h₀
  have hu' : 0 ≤ U := by
    change 0 ≤ (∫ t, D t ^ 2 ∂ν) - (∫ t, (8 + 8 * s t) * f t ^ 2 ∂ν)
    rw [← hu.tsum_eq]
    refine tsum_nonneg fun i => mul_nonneg ?_ (sq_nonneg _)
    linarith only [sq_nonneg (i : ℝ), Nat.cast_nonneg (α := ℝ) i]
  have hs' : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have hm : 0 ≤ ∑' i, W i := le_trans (mul_nonneg (by norm_num) hs') hw'
  have hv := self_fo_series (sq_nonneg p) hp hg F hf₁ hs ht hu hw.hasSum
  refine ⟨hw, ?_⟩
  linarith only [hv, hu', hw', mul_le_mul_of_nonneg_right hχ hs',
    mul_le_mul_of_nonneg_right hA hm, mul_le_mul_of_nonneg_right hτ (sq_nonneg (F 3))]

end HarmonicMap
