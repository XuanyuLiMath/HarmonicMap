module

public import HarmonicMap.Defs.SelfNE
public import HarmonicMap.SixSphere.SelfMYIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact scalar cost

III.7B.3 of `main.tex`. Use the monomial recurrence in the
radius, with the mixed coefficient retained as a signed input.
-/

open MeasureTheory Metric Set Matrix Finset
open scoped ContDiff RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝔽" => EuclideanSpace ℝ (Fin 6)
local notation "𝕊" => sphere (0 : 𝔼) 1
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "μ" => sphereMeasure 𝔼
local notation "σ" => sphereMeasure 𝔽
local notation "𝓛" => Lp ℝ 2 σ
local notation "𝓑" => (Fin 6 → 𝓛)
local notation "𝓢" => (𝓛 × 𝓛 × 𝓑)
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- The integrated pure scalar return in (EV10). -/
theorem self_ne_pure (a : 𝔼) (ha : ‖a‖ = 1) (X Y V : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, selfNEC X Y V (Real.sqrt (1 - t ^ 2)) ∂ν) =
      705707 / 423500 * X - 1.12 * Y + 2.8 * V := by
  intro ν
  let c : ℕ → ℝ
    | 0 => 67531 / 5500 * X + 287 / 25 * Y + 14 / 5 * V
    | 2 => -29211 / 1100 * X - 147 / 10 * Y
    | 4 => 41157 / 1760 * X
    | 6 => -90 / 11 * X
    | _ => 0
  refine self_my_integral a ha (selfNEC X Y V) 7 c _ ?_ ?_
  · intro r
    norm_num [selfNEC, sum_range_succ, c]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

end HarmonicMap
