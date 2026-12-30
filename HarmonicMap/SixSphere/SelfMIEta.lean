module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform derivative weights

III.7C.1 of `main.tex`. Keep the inverse estimates affine in
the denominators until the upper endpoint of the moment interval.
-/

public section

namespace HarmonicMap

/-- The three derivative factors in (FI5) exceed their uniform lower bounds. -/
theorem self_mi_eta {g ν ξ ζ : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 5 / 3)
    (hν : ν ≤ 1 / 112) (hξ : ξ ≤ g / (244 + 60 * g)) (hζ : ζ ≤ g / (188 + 60 * g)) :
    0.87 ≤ 1 - 8.30 * (1.5 * ν + 0.40 * ξ) ∧
      0.885 ≤ 1 - 8.30 * (0.60 * ν + 0.98 * ξ + 0.63 * ζ) ∧
      0.90 ≤ 1 - 8.30 * (0.15 * ν + (6 / 7) * ζ) := by
  have hx : ξ ≤ 5 / 1032 := hξ.trans (by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hg'])
  have hz : ζ ≤ 5 / 864 := hζ.trans (by
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [hg'])
  refine ⟨?_, ?_, ?_⟩ <;> linarith only [hν, hx, hz]

end HarmonicMap
