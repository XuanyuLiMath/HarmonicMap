module

public import HarmonicMap.SixSphere.SelfWRParity
import HarmonicMap.SixSphere.SelfWRBessel
import HarmonicMap.SixSphere.SelfWREvenBand
import HarmonicMap.SixSphere.SelfWRLow
import HarmonicMap.SixSphere.SelfWRProjection
import HarmonicMap.SixSphere.SelfZonalByParts
import Mathlib.Tactic.Linarith

/-!
# The direct bound for the even weak average

III.4A.2, `main.tex` lines 13708–13778. The first
nonconstant pivot contributes 3.75 times the degree-two
mass. This pays for the second moment after reserving 28.9
on the entire even complement of the two lowest modes.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The even part of (WR) after the pointwise coefficient bounds. -/
theorem self_wr_even (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let m := ∫ t, f t ∂ν
    let b := 14 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν)
    (-83.68) * m ^ 2 + 84.9 / 14 * m * b + 0.7015 * b ^ 2 +
        28.9 * (∫ t, (f t - (m + 21 / 8 * (t ^ 2 - 1 / 7) * b)) ^ 2 ∂ν) ≤
      6.3536 * (∫ t, D t ^ 2 ∂ν) + 42.45 * (∫ t, (t * f t) ^ 2 ∂ν) +
        0.7789 * (∫ t, D t ^ 2 / (1 - t ^ 2) ∂ν) - 89.74 * (∫ t, f t ^ 2 ∂ν) +
        1.14 * (∫ t, (1 - t ^ 2) * D t ^ 2 ∂ν) := by
  intro ν m b
  have hz : ContinuousOn (fun t => t * f t) (Icc (-1) 1) := continuousOn_id.mul hf
  obtain ⟨L, hl, hl'⟩ := self_wr_bessel a ha hf hD hd
  obtain ⟨h₀, h₂, hs, hm⟩ := self_wr_low a ha hf
  have h := self_wr_even_band (selfZonalCoeff ν f) (selfZonalCoeff ν D)
    (selfZonalCoeff ν (fun t => t * f t)) (self_zonal_by_parts a ha hf hD hd)
    (self_zonal_mul a ha hf) (self_zonal_parseval a ha hD) (self_zonal_parseval a ha hz)
    hl (self_wr_even_mass a ha hf he)
  have hp := self_wr_projection a ha hf hD hd
  rw [hm]
  rw [h₀] at h ⊢
  have ht := congrArg (fun y : ℝ => m * y) h₂
  linarith only [h, hp, hl', ht, hs, sq_nonneg b]

end HarmonicMap
