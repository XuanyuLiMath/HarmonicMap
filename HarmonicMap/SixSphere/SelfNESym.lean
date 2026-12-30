module

public import HarmonicMap.Defs.SelfNE
public import HarmonicMap.SixSphere.SelfMYIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact symmetric coefficients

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

/-- The integrated symmetric contraction in (EV10). -/
theorem self_ne_sym (a : 𝔼) (ha : ‖a‖ = 1) (B Z W : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, selfNES B Z W (Real.sqrt (1 - t ^ 2)) ∂ν) =
      9095475973 / 171600000 * B - 648280687 / 8008000 * Z - 3692209 / 42000 * W := by
  intro ν
  let c : ℕ → ℝ
    | 0 => 2102931 / 8000 * B + 23739 / 400 * Z - 168 / 5 * W
    | 2 => -279424389 / 800000 * B + 8411577 / 80000 * Z + 9027 / 800 * W
    | 4 => -962735773 / 1600000 * B - 80429877 / 160000 * Z - 334883 / 4000 * W
    | 6 => 9901401 / 12500 * B + 35135787 / 160000 * Z - 561 / 2000 * W
    | 8 => -341649 / 320000 * B + 11781 / 16000 * Z
    | _ => 0
  refine self_my_integral a ha (selfNES B Z W) 9 c _ ?_ ?_
  · intro r
    norm_num [selfNES, sum_range_succ, c]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

end HarmonicMap
