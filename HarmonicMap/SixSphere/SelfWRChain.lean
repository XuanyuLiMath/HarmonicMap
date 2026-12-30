module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Finite square completion for the weak radial coefficients

III.4A.2–3, `main.tex` lines 13708–13817. Consecutive indices encode
successive degrees of either parity. The first pivot may have either sign.
-/

open Finset

public section

namespace HarmonicMap

/-- Lower bounds on the pivots give a sum of squares with a terminal diagonal term. -/
theorem self_wr_chain (D B P F : ℕ → ℝ) (hp' : ∀ i, 0 < P (i + 1))
    (hd : ∀ i, P i + B i ^ 2 / P (i + 1) ≤ D i) (n : ℕ) :
    P 0 * F 0 ^ 2 + (∑ i ∈ range n, P (i + 1) * (F (i + 1) - B i / P (i + 1) * F i) ^ 2) ≤
      (∑ i ∈ range n, (D i * F i ^ 2 - 2 * B i * F i * F (i + 1))) + P n * F n ^ 2 := by
  induction n with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ, sum_range_succ, ← add_assoc]
    refine (add_le_add ih le_rfl).trans ?_
    rw [add_assoc, add_assoc]
    refine add_le_add le_rfl ?_
    calc
      _ = (P i + B i ^ 2 / P (i + 1)) * F i ^ 2 - 2 * B i * F i * F (i + 1) +
          P (i + 1) * F (i + 1) ^ 2 := by
        field_simp [(hp' i).ne']
        ring
      _ ≤ _ := add_le_add
        (sub_le_sub (mul_le_mul_of_nonneg_right (hd i) (sq_nonneg _)) le_rfl) le_rfl

end HarmonicMap
