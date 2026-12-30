module

public import HarmonicMap.SixSphere.SelfLJEven
public import HarmonicMap.SixSphere.SelfLDBalance
public import HarmonicMap.SixSphere.SelfAngularBudget
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# The comparison after eliminating the high mean

III.6B.1 of `main.tex`. The parameter restriction on C and
C₀ is exactly (6B.2). Keep the first-mode and scalar parts of the
comparison unchanged for the next steps.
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

private theorem lj_radial (g p δ : ℝ) (hg : 0 ≤ g) (hd : 0 ≤ δ) :
    0.012 + 0.22 * g + 0.04 * p ^ 2 + 0.15 * δ ≤
      g + (0.05 + 0.19 * p ^ 2) + δ := by
  linarith only [sq_nonneg p, hg, hd]

/-- Elimination of the high mean for every admissible choice in (6B.2). -/
theorem self_lj_balance {u : 𝔼 → 𝔼} (hu : IsSmoothLink 6 6 u)
    {e f : OrthonormalBasis (Fin 7) ℝ 𝔼} {α x : Fin 7 → ℝ}
    (hA : ∀ i, firstHarmonic u (e i) = α i • f i)
    (hD : selfLDBalance u e f α x) :
    let ε := 75 * Real.pi / 256 - (∑ i : Fin 6, α i.castSucc) / 7
    0 ≤ ε → x (Fin.last 6) < 0.10 → ε < 0.01465 + 0.040 * x (Fin.last 6) →
      selfLJBalance u e f α x := by
  intro ε he hl he'
  obtain ⟨hz, hh⟩ := self_angular_mean he hl he'
  unfold selfLJBalance
  intro M₀ ρ₀ S₀ p a b₀ π₀ b v g β y₀ R l δ j hB d₀ χ δ₁ a₀ d s₀ ℓ w m c γ t C M D Ps
    τ ζ C₁ C₀ hτ hw hc hc₀ hb
  have hg : 0 ≤ g := by unfold g; positivity
  have hδ : 0 ≤ δ₁ := by unfold δ₁ R l; positivity
  have hd : d ≤ a₀ := lj_radial g p δ₁ hg hδ
  have hj := self_lj_even hu hA l R δ hB d₀ c a₀ d (2.2 * χ) τ ζ C₁ C₀ hτ hw hc hc₀ hd
    (by rw [abs_of_nonneg hz]; exact hh.le) hb
  exact le_trans (add_le_add (add_le_add hj le_rfl) le_rfl) hD

end HarmonicMap
