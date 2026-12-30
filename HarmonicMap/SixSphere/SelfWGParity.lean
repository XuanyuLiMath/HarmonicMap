module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Separating the two parity costs

III.4G.1 of `main.tex`, lines 15980–16025. The product condition
on the two positive weights controls either sign of the mixed
inner product in the first angular harmonic.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Two positive weights with product at least one absorb the scalar cross term. -/
theorem self_wg_split (τ υ e o : ℝ) (ht : 0 < τ) (hv : 0 < υ) (h : 1 ≤ τ * υ) :
    2 * e * o ≤ τ * e ^ 2 + υ * o ^ 2 := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right h (mul_nonneg (sq_nonneg e) (sq_nonneg o)),
    sq_nonneg (τ * e ^ 2 - υ * o ^ 2)]

/-- The paired values at opposite heights are bounded by separate even and odd costs. -/
theorem self_wg_parity {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (E O : V) (a w τ υ : ℝ) (ht : 0 < τ) (hv : 0 < υ) (h : 1 ≤ τ * υ) :
    ((a - w) ^ 2 * ‖E + O‖ ^ 2 + (-a - w) ^ 2 * ‖O - E‖ ^ 2) / 2 ≤
      (a ^ 2 + w ^ 2) * ((1 + τ) * ‖E‖ ^ 2 + (1 + υ) * ‖O‖ ^ 2) := by
  have hs := self_wg_split τ υ ‖E‖ ‖O‖ ht hv h
  obtain ⟨hl, hu⟩ := abs_le.mp (abs_real_inner_le_norm E O)
  have hm : 0 ≤ τ * ‖E‖ ^ 2 + υ * ‖O‖ ^ 2 - 2 * ⟪E, O⟫ := by linarith only [hs, hu]
  have hp : 0 ≤ τ * ‖E‖ ^ 2 + υ * ‖O‖ ^ 2 + 2 * ⟪E, O⟫ := by linarith only [hs, hl]
  rw [norm_add_sq_real, norm_sub_sq_real, real_inner_comm E O]
  linarith only [mul_nonneg (sq_nonneg (a - w)) hm, mul_nonneg (sq_nonneg (-a - w)) hp]

end HarmonicMap
