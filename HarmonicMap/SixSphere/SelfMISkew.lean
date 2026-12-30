module

public import HarmonicMap.Defs.SelfLG
public import HarmonicMap.Defs.SelfET
public import HarmonicMap.Defs.SelfLY
import Mathlib.Tactic.Linarith

/-!
# Skew potential bounds in (FI5)

III.7C.1 of `main.tex`. Bound the initial potential below by a
quadratic in the radius. Both deductions attain their maxima at
squared height one.
-/

public section

namespace HarmonicMap

/-- The three pointwise bounds for the skew row before applying its weights. -/
theorem self_mi_skew {p r : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    let x := 1 - r ^ 2
    25.7 ≤ selfETSkew p r ∧ selfLGSkew x ≤ 516 ∧ selfLYSkew x ≤ 1780 := by
  intro x
  have hx : 0 ≤ x := sub_nonneg.mpr (pow_le_one₀ hr hr')
  have hs : 0 ≤ 1 - x := by unfold x; linarith only [sq_nonneg r]
  have h₁ := mul_nonneg hx hs
  have h₂ := mul_nonneg hx (sq_nonneg (1 - x))
  refine ⟨?_, ?_, ?_⟩
  · have h : 29.795 + 8.24 * p + 0.684 * p ^ 2 ≤ 38.72 := by
      linarith only [hp', pow_le_one₀ (n := 2) hp hp']
    refine le_trans (b := 36.06 + 36.36 * r ^ 2 - 38.72 * r) ?_ ?_
    · linarith only [sq_nonneg (36.36 * r - 19.36)]
    · dsimp only [selfETSkew]
      unfold x at hx
      linarith only [mul_le_mul_of_nonneg_right h hr, mul_nonneg (sq_nonneg r) hx,
        mul_le_mul_of_nonneg_left hr' (sq_nonneg r), sq_nonneg r]
  · unfold selfLGSkew
    linarith only [hs, h₁, h₂]
  · unfold selfLYSkew
    linarith only [hs, h₁, h₂]

end HarmonicMap
