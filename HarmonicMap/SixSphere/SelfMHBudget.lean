module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The available cost in (FI18)

III.7A.1 of `main.tex`. Use the reserve from the moment
bounds to retain the full margin in (6B.2).
-/

public section

namespace HarmonicMap

/-- The two fixed costs, the upper bound for the first and their joint margin. -/
theorem self_mh_budget {l y g R χ : ℝ} (hl : 0 ≤ l) (hy : 0 ≤ y) (hg : 0 ≤ g)
    (hR : 0 ≤ R) (hb : 14.4 * y + 9.6 * (R + 10 * l) ≤ 25.2)
    (hc : 0.5016 * y ≤ 2.2 - 2.2 * χ - 15.25 * l * R) :
    let δ₁ := 0.08 * (R + 10 * l)
    let a := g + (0.05 + 0.19 * y) + δ₁
    let d := 0.012 + 0.22 * g + 0.04 * y + 0.15 * δ₁
    let C := 28 * g + 1 + 3.60 * y + 30 * δ₁
    let C₀ := 0.30 + 0.50 * y
    0 < C ∧ 0 < C₀ ∧ C ≤ 28 * g + 7.3 ∧
      C + C₀ + (0.068 + 0.08 * g + 0.0441 * y + 0.6 * δ₁) ≤
        36 * (a - d) + 2.2 - 2.2 * χ - 15.25 * l * R - 1.406 * y / 0.8 ∧
      C + C₀ ≤ 36 * (a - d) + 2.2 - 2.2 * χ - 15.25 * l * R - 1.406 * y / 0.8 := by
  intro δ₁ a d C C₀
  have hδ : 0 ≤ δ₁ := by unfold δ₁; positivity
  rw [show 1.406 * y / 0.8 = 1.7575 * y by ring]
  refine ⟨by unfold C; positivity, by unfold C₀; positivity, ?_, ?_, ?_⟩
  · unfold C δ₁
    linarith only [hb]
  · unfold C C₀ a d
    linarith only [hc]
  · unfold C C₀ a d
    linarith only [hc, hδ, hy, hg]

end HarmonicMap
