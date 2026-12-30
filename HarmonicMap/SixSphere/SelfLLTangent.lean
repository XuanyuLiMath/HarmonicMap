module

public import HarmonicMap.Defs.SelfLL
public import HarmonicMap.Defs.SelfHB
import Mathlib.Tactic.Linarith

/-!
# Tangent bounds for the angular quadratic

III.6B.2 of `main.tex`. The cubic potential has a double zero in its
tangent remainder at radius one. The singular term contributes a
second nonnegative remainder.
-/

public section

namespace HarmonicMap

/-- The two tangent lines at zero squared height bound the shifted potentials below. -/
theorem self_ll_tangent {p g r : ℝ} (d τ : ℝ) (hp : 0 ≤ p) (hg : 0 ≤ g)
    (hr : 0 < r) (hr' : r ≤ 1) :
    let s := r ^ 2
    let x := 1 - s
    selfLLCY p g d τ + selfLLLY p g τ * x ≤
      selfHBY p r - 1.24 + 14 + g * (3.28 / s) - d - τ * (1 - 6 * x) ∧
    selfLLCA p g d τ + selfLLLA p g τ * x ≤
      selfHBZ p r - 2.48 + g * (0.8 / s) - d - τ * (1 - 6 * x) := by
  intro s x
  have hi : 1 + x ≤ s⁻¹ := by
    rw [← one_div, le_div_iff₀ (sq_pos_of_pos hr)]
    unfold x s
    linarith only [sq_nonneg (1 - r ^ 2)]
  have hg' := mul_le_mul_of_nonneg_left hi hg
  have hy : 0 ≤ (29.795 + 11.5 * p) / 2 - 9.887 * (r + 0.5) := by
    linarith only [hp, hr']
  have ha : 0 ≤ (34.215 + 11.5 * p) / 2 - 9.887 * (r + 0.5) := by
    linarith only [hy]
  unfold x s at hg' ⊢
  constructor
  · rw [div_eq_mul_inv]
    unfold selfLLCY selfLLLY selfHBY
    linarith only [hg', mul_nonneg (sq_nonneg (1 - r)) hy]
  · rw [div_eq_mul_inv]
    unfold selfLLCA selfLLLA selfHBZ
    linarith only [hg', mul_nonneg (sq_nonneg (1 - r)) ha]

end HarmonicMap
