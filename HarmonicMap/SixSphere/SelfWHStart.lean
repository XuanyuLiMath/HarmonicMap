module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Starting values for the weak multipliers

III.4E.2, `main.tex` lines 15262–15282. Rational tangent bounds for the
square roots give affine majorants increasing up to the right endpoint.
-/

public section

namespace HarmonicMap

/-- The two initial bounds in (AW3) and the refined bound at degree three. -/
theorem self_wh_start {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 0.10) :
    Real.sqrt (190 * (1 - 1.63 * l)) + 0.5 * Real.sqrt (826 * l) < 17.4 ∧
    Real.sqrt (89 * (1 - 1.63 * l)) + 0.5 * Real.sqrt (855 * l) < 13.4 ∧
    0.94 * Real.sqrt (190 * (1 - 1.63 * l)) + 0.621 * Real.sqrt (826 * l) + 2.14 < 20.3 := by
  have hp : 0 ≤ 1 - 1.63 * l := by linarith only [hl']
  have h₁ := Real.sq_sqrt (show 0 ≤ 190 * (1 - 1.63 * l) by positivity)
  have h₂ := Real.sq_sqrt (show 0 ≤ 826 * l by positivity)
  have ht := sq_nonneg (Real.sqrt (190 * (1 - 1.63 * l)) - 12.6)
  have hu := sq_nonneg (Real.sqrt (826 * l) - 9.1)
  refine ⟨?_, ?_, ?_⟩
  · linarith only [hl', h₁, h₂, ht, hu]
  · linarith only [hl', Real.sq_sqrt (show 0 ≤ 89 * (1 - 1.63 * l) by positivity),
      Real.sq_sqrt (show 0 ≤ 855 * l by positivity),
      sq_nonneg (Real.sqrt (89 * (1 - 1.63 * l)) - 8.63),
      sq_nonneg (Real.sqrt (855 * l) - 9.25)]
  · linarith only [hl', h₁, h₂, ht, hu]

/-- Radius bounds used to refine the first multiplier above squared height one quarter. -/
theorem self_wh_radius {x r : ℝ} (hx : 0 ≤ x) (hr : 0 ≤ r) (he : r ^ 2 = 1 - x) :
    (1 - x) * (84 + 98 * x + 91 * x ^ 2) ≤ 89 ∧
    Real.sqrt r * Real.sqrt x ≤ 0.621 ∧
    (0.25 ≤ x → Real.sqrt r ≤ 0.94) := by
  refine ⟨?_, ?_, ?_⟩
  · linarith only [mul_nonneg hx (sq_nonneg (x - 0.25)), sq_nonneg (x - 0.25), hx]
  · apply le_of_sq_le_sq _ (by norm_num)
    rw [mul_pow, Real.sq_sqrt hr, Real.sq_sqrt hx, show x = 1 - r ^ 2 by linarith only [he]]
    linarith only [hr, mul_nonneg (show 0 ≤ r + 2 * 0.5774 by positivity)
      (sq_nonneg (r - 0.5774))]
  · intro h
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt hr]
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [he, h]

end HarmonicMap
