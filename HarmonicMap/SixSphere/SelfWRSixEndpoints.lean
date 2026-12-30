module

public import HarmonicMap.SixSphere.SelfWRSixMoments
import HarmonicMap.SixSphere.SelfWRSixLower
import HarmonicMap.SixSphere.SelfWRSixUpper
import HarmonicMap.SixSphere.SelfWRSixSquareZero
import HarmonicMap.SixSphere.SelfWRSixSquareOne
import HarmonicMap.SixSphere.SelfWRSixPivots
import Mathlib.Tactic.Ring

/-!
# The projected norms at zero and one

III.4B.3, `main.tex` lines 14266–14308. Subtract exactly the
projections onto the constant and the centered squared height.
-/

open MeasureTheory Metric
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

private theorem six_project_zero (a : 𝔼) (ha : ‖a‖ = 1) (b z : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 1.8 * b + z
    let C := ∫ t, selfWRSixW (t ^ 2) * selfWRSixA b Y (t ^ 2) * selfWRSixF b Y (t ^ 2) ∂ν
    let f := fun t : ℝ => selfWRSixB b Y C 0 (t ^ 2)
    (∫ t, f t ^ 2 ∂ν) - (∫ t, f t ∂ν) ^ 2 - 147 / 4 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν) ^ 2 ≤
      selfWRSixR b Y ^ 2 * (0.07 * b ^ 2 + 0.215 * Y ^ 2) := by
  intro ν Y C f
  apply sub_nonneg.mp
  refine (self_wr_six_sextic_zero b z).trans_eq ?_
  unfold f C Y
  rw [self_wr_six_average a ha b z, self_wr_six_square_zero a ha b z,
    self_wr_six_mean_zero a ha b z, self_wr_six_moment_zero a ha b z]
  unfold selfWRSixR
  ring

private theorem six_project_one (a : 𝔼) (ha : ‖a‖ = 1) (b z : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let Y := 1.8 * b + z
    let C := ∫ t, selfWRSixW (t ^ 2) * selfWRSixA b Y (t ^ 2) * selfWRSixF b Y (t ^ 2) ∂ν
    let f := fun t : ℝ => selfWRSixB b Y C 1 (t ^ 2)
    (∫ t, f t ^ 2 ∂ν) - (∫ t, f t ∂ν) ^ 2 - 147 / 4 * (∫ t, (t ^ 2 - 1 / 7) * f t ∂ν) ^ 2 ≤
      selfWRSixR b Y ^ 2 * (0.07 * b ^ 2 + 0.215 * Y ^ 2) := by
  intro ν Y C f
  apply sub_nonneg.mp
  refine (self_wr_six_sextic_one b z).trans_eq ?_
  unfold f C Y
  rw [self_wr_six_average a ha b z, self_wr_six_square_one a ha b z,
    self_wr_six_mean_one a ha b z, self_wr_six_moment_one a ha b z]
  unfold selfWRSixR
  ring

/-- Both sextic checks in unshifted moment coordinates. -/
theorem self_wr_six_endpoints (a : 𝔼) (ha : ‖a‖ = 1) (b Y : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let C := ∫ t, selfWRSixW (t ^ 2) * selfWRSixA b Y (t ^ 2) * selfWRSixF b Y (t ^ 2) ∂ν
    let f := fun i (t : ℝ) => selfWRSixB b Y C i (t ^ 2)
    let V := fun i => (∫ t, f i t ^ 2 ∂ν) - (∫ t, f i t ∂ν) ^ 2 -
      147 / 4 * (∫ t, (t ^ 2 - 1 / 7) * f i t ∂ν) ^ 2
    let H := selfWRSixR b Y ^ 2 * (0.07 * b ^ 2 + 0.215 * Y ^ 2)
    V 0 ≤ H ∧ V 1 ≤ H := by
  have h (z : ℝ) := And.intro (six_project_zero a ha b z) (six_project_one a ha b z)
  simpa only [show 1.8 * b + (Y - 1.8 * b) = Y by ring] using h (Y - 1.8 * b)

end HarmonicMap
