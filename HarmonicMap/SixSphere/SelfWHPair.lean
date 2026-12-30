module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring

/-!
# Pairing the raising and lowering components with one weak degree

III.4E.2, (AW3) of `main.tex`. Divide the two projected contractions
by their own positive factors. This keeps the two norms separate
for the orthogonal decomposition of each strong degree.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

private theorem wh_pair_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Y : E) (c : ℝ) {u : ℝ} (hu : 0 < u) :
    |c * ⟪X, Y⟫| ≤ |u * c| * ‖u⁻¹ • X‖ * ‖Y‖ := by
  have he : |u * c| * ‖u⁻¹ • X‖ = |c| * ‖X‖ := by
    rw [abs_mul, abs_of_pos hu, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu)]
    calc
      _ = (u * u⁻¹) * (|c| * ‖X‖) := by ring
      _ = _ := by rw [mul_inv_cancel₀ hu.ne', one_mul]
  rw [he, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm X Y) (abs_nonneg _)

/-- The two orthogonally normalized components contributing to a single weak field. -/
theorem self_wh_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X Z Y : E) (r c d : ℝ) {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |2 * r * (c * ⟪X, Y⟫ + d * ⟪Z, Y⟫)| ≤
      2 * |u * (r * c)| * ‖u⁻¹ • X‖ * ‖Y‖ + 2 * |v * (r * d)| * ‖v⁻¹ • Z‖ * ‖Y‖ := by
  rw [mul_assoc, mul_add, ← mul_assoc r c, ← mul_assoc r d, abs_mul, abs_of_pos two_pos]
  refine le_trans (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (wh_pair_one X Y (r * c) hu) (wh_pair_one Z Y (r * d) hv))) zero_le_two) ?_
  exact le_of_eq (by ring)

end HarmonicMap
