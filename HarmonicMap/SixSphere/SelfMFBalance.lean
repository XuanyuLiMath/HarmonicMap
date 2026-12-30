module

public import HarmonicMap.SixSphere.SelfMFEven

/-!
# The comparison for all three fractions

III.6B.4 of `main.tex`. The projection payment is valid for
every real choice and at zero input.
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

/-- The remaining weights and the fractions in (6B.6) are independent. -/
theorem self_mf_balance {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (hP : selfMDBalance u e f α x) : selfMFBalance u e f α x := by
  unfold selfMFBalance
  intro M₀ ρ₀ S₀ p a b₀ π₀ b v g β y₀ R l δ j hB d₀ χ δ₁ a₀ d s₀ ℓ w m c
    γ t C M D Ps ζ ζ' C₁ C₀ x₁ x₂ x₃ hw hw' hc hc₀ hb
  have h := self_mf_even hu e f α l R δ hB d₀ c ζ ζ' C₁ C₀ x₁ x₂ x₃ hw hc
  exact le_trans (add_le_add (add_le_add h le_rfl) le_rfl) (hP ζ ζ' C₁ C₀ hw hw' hc hc₀ hb)

end HarmonicMap
