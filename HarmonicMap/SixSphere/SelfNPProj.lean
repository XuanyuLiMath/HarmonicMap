module

public import HarmonicMap.SixSphere.SelfNPParts
import Mathlib.Tactic.Ring

/-!
# Signed projection of the whole scalar source

III.7B.6 of `main.tex`. Use the same minimizing triple in all
three projections of each of the four ordered pairs.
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

local notation "𝓡" => (ℝ × ℝ × ℝ)

private theorem np_aggregate (x y z : ℝ) (r s u₁ u₂ v₁ v₂ : 𝓡) (X V Y B Z W : ℝ) :
    0.84 * selfNPLow X V Y x y z + Real.sqrt 5 / 6 *
      (selfNPBlock (X ^ 2) Y Y (V ^ 2) r s u₁ u₂ + selfNPBlock B Z Z W r s v₁ v₂) =
    selfNNMode x y z r s u₁ u₂ v₁ v₂ X V Y B Z W := by
  unfold selfNPLow selfNPBlock selfNNMode selfNNProduct
  ring

/-- All the products entering (FI14) with the price for the second row of the tail table. -/
theorem self_np_proj (a : 𝔼) (ha : ‖a‖ = 1) (X V Y B Z W : ℝ) (u₁ u₂ v₁ v₂ : 𝓡)
    {F G H : ℝ → ℝ} {P Q : ℝ → 𝓡} {x y z r₃ r₅ r₇ s₃ s₅ s₇ : 𝓡} :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    selfNLBound ν F x 0.41 → selfNLBound ν G y 0.79 → selfNLBound ν H z 0.27 →
    selfNPRow ν P r₃ r₅ r₇ 3.8 21.2 63.5 → selfNPRow ν Q s₃ s₅ s₇ 2.1 11.6 35 →
    selfNLBound ν (fun t =>
        0.84 * selfNPLow X V Y (F t) (G t) (H t) + Real.sqrt 5 / 6 *
          (selfNPBlock (X ^ 2) Y Y (V ^ 2) (P t) (Q t) u₁ u₂ +
            selfNPBlock B Z Z W (P t) (Q t) v₁ v₂))
        (selfNNMode x.1 y.1 z.1 r₃ s₃ u₁ u₂ v₁ v₂ X V Y B Z W,
        selfNNMode x.2.1 y.2.1 z.2.1 r₅ s₅ u₁ u₂ v₁ v₂ X V Y B Z W,
        selfNNMode x.2.2 y.2.2 z.2.2 r₇ s₇ u₁ u₂ v₁ v₂ X V Y B Z W)
        (selfNOPrice u₁ u₂ v₁ v₂ X V Y B Z W) := by
  intro ν hf hg hh hp hq
  have hl := self_np_low a ha X V Y hf hg hh
  have hr := self_np_block a ha (X ^ 2) Y Y (V ^ 2) u₁ u₂ hp hq
  have hs := self_np_block a ha B Z Z W v₁ v₂ hp hq
  rw [← np_aggregate, ← np_aggregate, ← np_aggregate]
  exact self_nl_add a ha (Real.sqrt 5 / 6) (self_nl_scale hl 0.84) (self_np_add a ha hr hs)

end HarmonicMap
