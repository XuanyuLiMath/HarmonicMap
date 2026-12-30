module

public import HarmonicMap.SixSphere.SelfMIFloors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Three weights for the inverse terms

III.7C.1 of `main.tex`. Use the lower bounds for the two
denominators and keep the order of the two fractions.
-/

public section

namespace HarmonicMap

/-- The rational weights just before (FI5), retaining the dependence on g. -/
theorem self_mi_weights {p g c C : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g)
    (hc : 0 ≤ c) (hc' : c ≤ 3) (hC : 28 * g + 1 ≤ C) :
    let δ := 0.05 + 0.19 * p ^ 2
    let ν := g / (4 * C)
    let ξ := g / (4 * selfLQY p g δ c)
    let ζ := g / (4 * selfLQZ p g δ c)
    0 ≤ ν ∧ 0 ≤ ξ ∧ ξ ≤ ζ ∧ ν ≤ 1 / 112 ∧
      ξ ≤ g / (244 + 60 * g) ∧ ζ ≤ g / (188 + 60 * g) := by
  intro δ ν ξ ζ
  obtain ⟨hy, -, hz, -⟩ := self_mi_floors hp hp' hg hc hc'
  change 61 + 15 * g ≤ selfLQY p g δ c at hy
  change 47 + 15 * g ≤ selfLQZ p g δ c at hz
  have h₁ : 0 < 4 * C := by linarith only [hg, hC]
  have h₂ : 0 < 4 * selfLQY p g δ c := by linarith only [hg, hy]
  have h₃ : 0 < 4 * selfLQZ p g δ c := by linarith only [hg, hz]
  refine ⟨div_nonneg hg h₁.le, div_nonneg hg h₂.le, div_le_div_of_nonneg_left hg h₃ ?_,
    (div_le_iff₀ h₁).mpr ?_, div_le_div_of_nonneg_left hg (by positivity) ?_,
    div_le_div_of_nonneg_left hg (by positivity) ?_⟩
  · unfold selfLQZ
    linarith
  · linarith only [hC]
  · linarith only [hy]
  · linarith only [hz]

end HarmonicMap
