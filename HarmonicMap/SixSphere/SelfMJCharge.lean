module

public import HarmonicMap.Defs.SelfMJCost
import Mathlib.Tactic.Ring

/-!
# Redistribution of the two inverse charges

III.6B.4 and III.7C.1 of `main.tex`. Group both prices by profile.
The same identity holds when a moment vanishes.
-/

open MeasureTheory Metric Set Matrix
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

private theorem mj_bound (ρ : Measure ℝ) (P : ℝ → ℝ) (α : ℝ) (W D : ℝ → ℝ) :
    selfLZBound ρ P α W D =
      8.30 * α * selfMGEnergy ρ W D + selfMJMass ρ P W := rfl

/-- Charge the mean and the varying quadratic estimate exactly once. -/
theorem self_mj_charge (ρ : Measure ℝ) (p g δ c C : ℝ)
    (h : ℝ → ℝ) (S N : ℝ → 𝕄) (h' : ℝ → ℝ) (S' N' : ℝ → 𝕄) :
    let ν := g / (4 * C)
    let ξ := g / (4 * selfLQY p g δ c)
    let ζ := g / (4 * selfLQZ p g δ c)
    let Y := selfLQMuY p g δ c
    let Z := selfLQMuZ p g δ c
    let B := selfLQMuN p g δ c
    let W := fun t => ‖S t‖
    let D := fun t => ‖S' t‖
    let V := fun t => ‖N t‖
    let F := fun t => ‖N' t‖
    ν * selfMJMean ρ h S N h' S' N' + selfMDCharge ρ 2 p g δ c h S N h' S' N' =
      (8.30 * (1.5 * ν + 0.40 * ξ) * selfMGEnergy ρ h h' +
          1.5 * ν * selfMJMass ρ selfLGTrace h + 2 * ξ * selfMJMass ρ selfLYTrace h +
          44.5 * g * Y * (∫ t, h t ^ 2 ∂ρ)) +
      (8.30 * (0.60 * ν + 0.98 * ξ + 0.63 * ζ) * selfMGEnergy ρ W D +
          3 * ν * selfMJMass ρ selfLGSym W + 2 * ξ * selfMJMass ρ selfLYLower W +
          ζ * selfMJMass ρ selfLYUpper W + g * (17 * Y + 24 * Z) * (∫ t, W t ^ 2 ∂ρ)) +
      (8.30 * (0.15 * ν + (6 / 7) * ζ) * selfMGEnergy ρ V F +
          1.25 * ν * selfMJMass ρ selfLGSkew V + (10 / 7) * ζ * selfMJMass ρ selfLYSkew V +
          (460 / 7) * g * B * (∫ t, V t ^ 2 ∂ρ)) := by
  intro ν ξ ζ Y Z B W D V F
  dsimp only [selfMJMean, selfMDCharge, selfMDFull, selfMDMean, W, D, V, F, ν, ξ, ζ, Y, Z, B]
  simp only [mj_bound, div_eq_mul_inv, _root_.mul_inv_rev]
  ring

end HarmonicMap
