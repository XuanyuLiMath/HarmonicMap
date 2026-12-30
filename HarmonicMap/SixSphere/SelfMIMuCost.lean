module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Three rational bounds for the inverse costs

III.7C.1 of `main.tex`. The weighted sum reduces to a quartic.
Use g(g − 1)² to control the only negative coefficient.
-/

public section

namespace HarmonicMap

/-- The two correction bounds and the sharper weighted bound after (FI7). -/
theorem self_mi_mu_cost {g : ℝ} (hg : 0 ≤ g) :
    let y := 1 / (29.65 + 5.9 * g) - 1 / (63.2 + 18 * g)
    let z := 1 / (30.85 + 3.36 * g) - 1 / (49.2 + 18 * g)
    y < 0.018 ∧ z < 0.015 ∧ 17 * y + 24 * z < 0.62 := by
  intro y z
  have h₁ : 0 < 29.65 + 5.9 * g := by positivity
  have h₂ : 0 < 63.2 + 18 * g := by positivity
  have h₃ : 0 < 30.85 + 3.36 * g := by positivity
  have h₄ : 0 < 49.2 + 18 * g := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold y
    field_simp
    linarith only [hg, sq_nonneg g]
  · unfold z
    field_simp
    linarith only [sq_nonneg g, sq_nonneg (g - 2.12)]
  · unfold y z
    field_simp
    linarith only [hg, sq_nonneg g, sq_nonneg (g ^ 2), sq_nonneg (g - 0.68),
      mul_nonneg hg (sq_nonneg (g - 1))]

end HarmonicMap
