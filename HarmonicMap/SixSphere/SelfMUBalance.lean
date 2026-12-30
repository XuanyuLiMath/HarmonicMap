module

public import HarmonicMap.SixSphere.SelfMUApply
import Mathlib.Tactic.Linarith

/-!
# The finite comparison on the chosen frame

III.6B.4 of `main.tex`. Insert the three inverse bounds and retain the
signed fixed terms, including the full shift and both low costs.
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


private theorem mu_combine {I K L A B C D E F T : ℝ}
    (h : I ≤ K + L + T) (he : K + L + A - B - C - D - E + F + T ≤ 0) :
    I + (A - B - C - D - E) + F ≤ 0 := by
  linarith only [h, he]

/-- The necessary inequality at the end of III.6B.4, with no variable radial profiles. -/
theorem self_mu_balance {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    (e f : OrthonormalBasis (Fin 7) ℝ 𝔼) {α x : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hα : ∀ i, 0 ≤ α i) (hs : 0 ≤ firstHarmonicMass u) (hx : ∀ i, 0 ≤ x i)
    (hsq : ∀ i, α i ^ 2 = firstHarmonicMass u * x i)
    (hl : selfMLBalance u e f α x) (hn : selfMNBalance u e f α x) :
    selfMUBalance u e f α x := by
  unfold selfMUBalance
  intro M₀ ρ₀ S₀ p a b₀ π₀ b v g β y₀ R l j hB d₀ δ₁ a₀ s₀ ℓ w m c γ t C M D Ps C₁ C₀ ν h₀ u₀ X V
    d m₁
  let δ := α (Fin.last 6) * (β + 95 * y₀)
  let q := δ ^ 2 / (4.52 - 2.23 * p ^ 2)
  obtain ⟨hw, -, he⟩ := hl
  have h := self_mu_apply hu e f hA hα hs hx hsq l R g m hB q b v m₁ hw hn
  dsimp only [selfMJEven] at he
  dsimp only [selfMUFixed]
  exact mu_combine h he

end HarmonicMap
