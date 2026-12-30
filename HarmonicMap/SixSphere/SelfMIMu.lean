module

public import HarmonicMap.SixSphere.SelfMIFloors
public import HarmonicMap.SixSphere.SelfMIMuCost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Inverse costs for the three angular rows

III.7C.1 of `main.tex`. Apply monotonicity to each denominator,
preserving the joint bound on the symmetric correction.
-/

public section

namespace HarmonicMap

/-- The correction estimates following (FI7), including the skew correction. -/
theorem self_mi_mu {p g c : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g)
    (hc : 0 ≤ c) (hc' : c ≤ 3) :
    let δ := 0.05 + 0.19 * p ^ 2
    selfLQMuY p g δ c < 0.018 ∧ selfLQMuZ p g δ c < 0.015 ∧
      selfLQMuN p g δ c < 0.018 ∧
      17 * selfLQMuY p g δ c + 24 * selfLQMuZ p g δ c < 0.62 := by
  intro δ
  obtain ⟨hy, hy', hz, hz', hY, hZ⟩ := self_mi_floors hp hp' hg hc hc'
  change 61 + 15 * g ≤ selfLQY p g δ c at hy
  change 47 + 15 * g ≤ selfLQZ p g δ c at hz
  have h₁ : selfLQMuY p g δ c ≤ 1 / (29.65 + 5.9 * g) - 1 / (63.2 + 18 * g) := by
    rw [selfLQMuY, one_div, one_div]
    exact sub_le_sub (inv_anti₀ (by positivity) hY) (inv_anti₀ (by linarith only [hg, hy]) hy')
  have h₂ : selfLQMuZ p g δ c ≤ 1 / (30.85 + 3.36 * g) - 1 / (49.2 + 18 * g) := by
    rw [selfLQMuZ, one_div, one_div]
    exact sub_le_sub (inv_anti₀ (by positivity) hZ) (inv_anti₀ (by linarith only [hg, hz]) hz')
  obtain ⟨hm, hn, hs⟩ := self_mi_mu_cost hg
  refine ⟨h₁.trans_lt hm, h₂.trans_lt hn, max_lt (h₁.trans_lt hm) ?_, ?_⟩
  · linarith only [h₂, hn]
  · linarith only [h₁, h₂, hs]

end HarmonicMap
