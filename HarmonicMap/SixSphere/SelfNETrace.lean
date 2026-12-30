module

public import HarmonicMap.Defs.SelfNE
public import HarmonicMap.SixSphere.SelfMYIntegral
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exact trace correction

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

/-- The integrated trace coefficient in (EV10). -/
theorem self_ne_trace (a : 𝔼) (ha : ‖a‖ = 1) (X Y V : ℝ) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    (∫ t, selfNEH X Y V (Real.sqrt (1 - t ^ 2)) ∂ν) =
      (-61070931811 / 7207200000 + 8848143 / 2621440 * Real.pi) * X +
      (-189302759 / 6864000 - 35000127 / 1048576 * Real.pi) * Y +
      (-6387791 / 252000 + 5267025 / 65536 * Real.pi) * V := by
  intro ν
  let c : ℕ → ℝ
    | 0 => -5998177 / 16000 * X - 360153 / 800 * Y - 652 / 5 * V
    | 1 => -851037 / 8000 * X + 1789029 / 3200 * Y + 9537 / 32 * V
    | 2 => 1389721463 / 1600000 * X + 121212141 / 160000 * Y + 176191 / 1600 * V
    | 3 => 2334219 / 16000 * X - 5332203 / 6400 * Y - 867 / 32 * V
    | 4 => -4850184227 / 9600000 * X - 84550041 / 320000 * Y + 334883 / 24000 * V
    | 5 => -39627 / 3200 * X + 18207 / 256 * Y
    | 6 => 243283 / 25000 * X - 11711929 / 320000 * Y + 187 / 4000 * V
    | 8 => 113883 / 640000 * X - 3927 / 32000 * Y
    | _ => 0
  refine self_my_integral a ha (selfNEH X Y V) 9 c _ ?_ ?_
  · intro r
    norm_num [selfNEH, sum_range_succ, c]
    ring
  · norm_num [sum_range_succ, c, selfWRMoment]
    ring

end HarmonicMap
