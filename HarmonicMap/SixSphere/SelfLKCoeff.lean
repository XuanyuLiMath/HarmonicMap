module

public import HarmonicMap.SixSphere.SelfFEProjection
public import HarmonicMap.SixSphere.SelfLEProj
import Mathlib.Tactic.Ring

/-!
# The zonal coefficients of the high residual

III.6B.2 of `main.tex`. Use the same projection onto 1 and x
as in (EV3). The coefficients from degree four on are unchanged.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Removing the two low modes, with the projection expressed in the signed height law. -/
theorem self_lk_coeff (a : 𝔼) (ha : ‖a‖ = 1) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let H := fun t => f t - selfLEProj ν f t
    selfZonalCoeff ν H 0 = 0 ∧ selfZonalCoeff ν H 2 = 0 ∧
      ∀ j, 4 ≤ j → selfZonalCoeff ν H j = selfZonalCoeff ν f j := by
  intro ν H
  let m := ∫ z, f z ∂ν
  let b := 14 * (∫ z, (z ^ 2 - 1 / 7) * f z ∂ν)
  have hh : H = fun t => f t - (m + 21 / 8 * (t ^ 2 - 1 / 7) * b) := by
    funext t
    unfold H selfLEProj m b
    ring
  rw [hh]
  exact (self_fe_projection a ha hf).2

end HarmonicMap
