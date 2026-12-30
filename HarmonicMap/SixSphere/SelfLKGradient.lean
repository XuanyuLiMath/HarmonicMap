module

public import HarmonicMap.SixSphere.SelfLHGap
public import HarmonicMap.SixSphere.SelfLKInverse
import Mathlib.Tactic.Ring

/-!
# The ordinary gradient of an angular quadratic

III.6B.2 of `main.tex`. The radial gap keeps the second mode.
The singular term is tested against both low modes in the weight s.
Their sum gives the projection onto the span of s.
-/

open MeasureTheory Metric Set
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- The ordinary gradient estimate in (EV5), in the 1,Q coordinates. -/
theorem self_lk_gradient (a : 𝔼) (ha : ‖a‖ = 1) {f D : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (-1) 1)) (hD : ContinuousOn D (Icc (-1) 1))
    (he : ∀ t ∈ Icc (-1) 1, f (-t) = f t)
    (hd : ∀ t ∈ Ioo (-1) 1, HasDerivAt f (D t / (1 - t ^ 2)) t) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    let s := fun t : ℝ => 1 - t ^ 2
    let H := fun t => f t - selfLEProj ν f t
    let F := selfZonalCoeff ν f
    let m := F 0
    let n := F 2
    let M := ∫ t, H t ^ 2 ∂ν
    (14 + 22 / 28) * m ^ 2 + 2 * (22 * Real.sqrt 27 / 28) * m * n +
      (36 - 22 / 28) * n ^ 2 + 36 * M ≤
        (∫ t, D t ^ 2 / s t ∂ν) + 12 * (∫ t, f t ^ 2 / s t ∂ν) := by
  intro ν s H F m n M
  have h := self_lh_gap a ha hf hD he hd
  have k := self_lk_inverse a ha hf
  refine le_trans (le_of_eq ?_) (add_le_add h k)
  change _ = 36 * M + 14 * n ^ 2 +
    ((14 + 22 / 28) * m ^ 2 + 2 * (22 * Real.sqrt 27 / 28) * m * n + (22 - 22 / 28) * n ^ 2)
  ring

end HarmonicMap
