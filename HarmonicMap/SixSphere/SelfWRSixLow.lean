module

public import HarmonicMap.SixSphere.SelfWRSixMoments
import HarmonicMap.SixSphere.SelfWRSixPivots
import Mathlib.Tactic.Ring

/-!
# Quartic bound before rescaling the weak cost

III.4B.2–3, `main.tex` lines 14255–14308. The shift is invertible
even when the second moment vanishes.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem wr_six_low_shift (a : 𝔼) (ha : ‖a‖ = 1) (b z : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 1.8 * b + z
    let C := ∫ t, selfWRSixW (t ^ 2) * selfWRSixA b Y (t ^ 2) * selfWRSixF b Y (t ^ 2) ∂ν
    let f := fun x => (selfWRSixD b Y x + selfWRSixW x * selfWRSixA b Y x ^ 2 / 14) *
      selfWRSixF b Y x ^ 2
    (∫ t, f (t ^ 2) ∂ν) - 0.08 * C ^ 2 ≤
      selfWRSixR b Y * (1.229 * b ^ 2 - 0.578 * b * Y + 0.504 * Y ^ 2) := by
  intro ν Y C f
  apply sub_nonneg.mp
  refine (self_wr_six_quartic b z).trans_eq ?_
  unfold C f Y
  rw [self_wr_six_four a ha b z, self_wr_six_average a ha b z]
  unfold selfWRSixR
  ring

/-- The low quartic estimate for arbitrary b and Y. -/
theorem self_wr_six_low (a : 𝔼) (ha : ‖a‖ = 1) (b Y : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let C := ∫ t, selfWRSixW (t ^ 2) * selfWRSixA b Y (t ^ 2) * selfWRSixF b Y (t ^ 2) ∂ν
    let f := fun x => (selfWRSixD b Y x + selfWRSixW x * selfWRSixA b Y x ^ 2 / 14) *
      selfWRSixF b Y x ^ 2
    (∫ t, f (t ^ 2) ∂ν) - 0.08 * C ^ 2 ≤
      selfWRSixR b Y * (1.229 * b ^ 2 - 0.578 * b * Y + 0.504 * Y ^ 2) := by
  have h := wr_six_low_shift a ha b (Y - 1.8 * b)
  simpa only [show 1.8 * b + (Y - 1.8 * b) = Y by ring] using h

end HarmonicMap
