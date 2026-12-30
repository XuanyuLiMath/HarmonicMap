module

public import HarmonicMap.SixSphere.SelfLMEven
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The smooth-link inequality after (EV5)

III.6B.2 of `main.tex`. The admissible weights retain the
restriction from (6B.2) and the positivity condition
on the high modes of the lowering column.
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
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

private theorem lm_slope {p g τ : ℝ} (hg : 0 ≤ g)
    (hy : 0 < selfLKW (selfLLLY p g τ) (6.1136 - τ)) :
    0 < selfLKW (selfLLLA p g τ) (6.1136 - τ) := by
  unfold selfLKW selfLLLY at hy
  unfold selfLKW selfLLLA
  linarith only [hg, hy]

/-- The full comparison after estimating the three angular columns in (EV5). -/
theorem self_lm_balance {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (hJ : selfLJBalance u e f α x) : selfLMBalance u e f α x := by
  unfold selfLMBalance
  intro M₀ ρ₀ S₀ p a b₀ π₀ b v g β y₀ R l δ j hB d₀ χ δ₁ a₀ d s₀ ℓ w m c γ t C M D Ps
    τ ζ C₁ C₀ hτ hw hc hc₀ hb hτ' hy
  have hz := lm_slope (show 0 ≤ g by unfold g; positivity) hy
  have hd : 0 ≤ d₀ := by unfold d₀; positivity
  have h := self_lm_even hu e f α l R δ hB d₀ c τ ζ C₁ C₀ hd hτ hτ' hy hz
  exact le_trans (add_le_add (add_le_add h le_rfl) le_rfl) (hJ τ ζ C₁ C₀ hτ hw hc hc₀ hb)

end HarmonicMap
