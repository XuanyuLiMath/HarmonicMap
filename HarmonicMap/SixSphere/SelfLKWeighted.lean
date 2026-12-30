module

public import HarmonicMap.SixSphere.SelfLKCoeff
public import HarmonicMap.SixSphere.SelfLKRow
public import HarmonicMap.SixSphere.SelfLKResidual
public import HarmonicMap.SixSphere.SelfZonalParity
public import HarmonicMap.SixSphere.SelfZonalSecond
import Mathlib.Tactic.Linarith

/-!
# The second derivative form in (EV5)

III.6B.2 of `main.tex`. Apply the gap of twelve to the derivative
of the high residual and restore the two low rows exactly.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The derivative term weighted by s, with both mixed entries. -/
theorem self_lk_weighted (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let H := fun t => f t - selfLEProj ν f t
    let F := selfZonalCoeff ν f
    let n := F 2
    let x := F 4
    let y := F 6
    let S := ∫ t, s t * H t ^ 2 ∂ν
    (selfZonalT 2 ^ 2 / 14 + selfZonalU 2 ^ 2 / 36) * n ^ 2 +
      2 * n * (-selfZonalU 2 * (selfZonalT 2 / 14 + selfZonalT 4 / 36) * x +
        selfZonalU 2 * selfZonalU 4 / 36 * y) + 12 * S ≤ ∫ t, s t * D t ^ 2 ∂ν := by
  intro ν s H F n x y S
  obtain ⟨T, ch, ct, eh, dh, ht⟩ := self_lk_residual a ha hf hD he hd
  obtain ⟨-, h₂, hh⟩ := self_lk_coeff a ha hf
  have h := self_lk_row h₂ hh (fun j hj => (self_zonal_even a ha he j hj).1)
    (fun j hj => (self_zonal_even a ha eh j hj).1)
    (self_zonal_second a ha hf hD hd) (self_zonal_second a ha ch ct dh)
  change 12 * S ≤ ∫ t, s t * T t ^ 2 ∂ν at ht
  exact (add_le_add h.le ht).trans_eq (sub_add_cancel _ _)

end HarmonicMap
