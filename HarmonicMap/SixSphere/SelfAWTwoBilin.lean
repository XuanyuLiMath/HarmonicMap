module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Real.Sqrt

/-!
# The four pairings at angular degree two

III.4C.3, `main.tex` lines 14749–14780. The two height parities
interchange the coefficients in each pair of terms in (AW2).
-/

open scoped RealInnerProductSpace

public section

namespace HarmonicMap

/-- Bound the degree-two interaction by the four products of angular norms. -/
theorem self_aw_two_bilin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (U W S R Q T : E) (c d a e r : ℝ) (hr : 0 ≤ r) :
    |r * (⟪S, c • W - a • U⟫ + ⟪R, c • U - a • W⟫) +
      Real.sqrt 3 * r * (⟪Q, d • U - e • W⟫ + ⟪T, d • W - e • U⟫)| ≤
      r * (|a| * ‖U‖ + |c| * ‖W‖) * ‖S‖ + r * (|c| * ‖U‖ + |a| * ‖W‖) * ‖R‖ +
      Real.sqrt 3 * r * ((|d| * ‖U‖ + |e| * ‖W‖) * ‖Q‖ +
        (|e| * ‖U‖ + |d| * ‖W‖) * ‖T‖) := by
  have h (X Y Z : E) (s t : ℝ) :
      |⟪X, s • Y - t • Z⟫| ≤ (|s| * ‖Y‖ + |t| * ‖Z‖) * ‖X‖ := by
    rw [← real_inner_comm X]
    refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg X))
    simpa only [norm_smul, Real.norm_eq_abs] using norm_sub_le (s • Y) (t • Z)
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg hr, mul_assoc r _ ‖S‖, mul_assoc r _ ‖R‖, ← mul_add,
      add_comm (|a| * ‖U‖)]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add (h S W U c a) (h R U W c a))) hr
  · have hr' := mul_nonneg (Real.sqrt_nonneg 3) hr
    rw [abs_mul, abs_of_nonneg hr', add_comm (|e| * ‖U‖)]
    exact mul_le_mul_of_nonneg_left
      ((abs_add_le _ _).trans (add_le_add (h Q U W d e) (h T W U d e))) hr'

end HarmonicMap
