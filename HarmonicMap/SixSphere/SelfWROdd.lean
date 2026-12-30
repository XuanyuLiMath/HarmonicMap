module

public import HarmonicMap.SixSphere.SelfWRParity
import HarmonicMap.SixSphere.SelfWRBessel
import HarmonicMap.SixSphere.SelfWROddBand
import HarmonicMap.SixSphere.SelfZonalByParts
import HarmonicMap.SixSphere.SelfZonalLow
import Mathlib.Tactic.Linarith

/-!
# The odd average after the degree-one term is removed

III.4A.3, `main.tex` lines 13780–13817, (WH0). Write the
tangent lower bound and the potential in the height variable.
-/

open MeasureTheory Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Projected kinetic and potential terms control the odd radial remainder. -/
theorem self_wr_odd (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t)
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = -f t) {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ ≤ 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, t * f t ∂ν) = 0 →
    (37 + 18 * τ) * (∫ t, f t ^ 2 ∂ν) - 28 * τ * (∫ t, (t * f t) ^ 2 ∂ν) ≤
      7.0376 * (∫ t, D t ^ 2 ∂ν) + 42.45 * (∫ t, (t * f t) ^ 2 ∂ν) +
        0.6763 * (∫ t, D t ^ 2 / (1 - t ^ 2) ∂ν) - 89.74 * (∫ t, f t ^ 2 ∂ν) := by
  intro ν h₀
  have hz : ContinuousOn (fun t => t * f t) (Icc (-1) 1) := continuousOn_id.mul hf
  obtain ⟨L, hl, hl'⟩ := self_wr_bessel a ha hf hD hd
  have hf' : selfZonalCoeff ν f 1 = 0 := by rw [(self_zonal_low ν f).2, h₀, mul_zero]
  have h := self_wr_odd_band (selfZonalCoeff ν f) (selfZonalCoeff ν D)
    (selfZonalCoeff ν (fun t => t * f t)) (self_zonal_by_parts a ha hf hD hd)
    (self_zonal_mul a ha hf) (self_zonal_parseval a ha hD) (self_zonal_parseval a ha hz)
    hl (self_wr_odd_mass a ha hf he) hf' ht ht'
  exact h.trans (sub_le_sub (add_le_add le_rfl (mul_le_mul_of_nonneg_left hl' (by norm_num)))
    le_rfl)

end HarmonicMap
