module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith

/-!
# Two vector directions in the moment bounds

III.7A.1 of `main.tex`. A nonnegative determinant controls
the mixed scalar product, including at a zero input.
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- The two-vector quadratic form with one positive diagonal. -/
theorem self_mh_gram {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b v : E) (a c d : ℝ) (ha : 0 < a) (hd : c ^ 2 ≤ a * d) :
    0 ≤ a * ‖b‖ ^ 2 + 2 * c * ⟪b, v⟫ + d * ‖v‖ ^ 2 := by
  have h := sq_nonneg ‖a • b + c • v‖
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul, norm_smul,
    mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs] at h
  apply nonneg_of_mul_nonneg_right _ ha
  linarith only [h, mul_le_mul_of_nonneg_right hd (sq_nonneg ‖v‖)]

end HarmonicMap
