module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Removing the zonal quadratic from the fourth-degree test

III.3E.6, `main.tex` lines 13487–13507. Subtract the projection
of the trace onto the zonal quadratic. The orthogonal transverse
rows keep their full squared norm in the resulting bound.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The two projection weights of the trace center in (M.11), before division by six. -/
theorem self_moment_eleven_remove (A Z : H) (B : Fin 6 → H) (q h : Fin 6 → ℝ) {c : ℝ}
    (hc : c ^ 2 = 7 / 396) (hz : ‖Z‖ ^ 2 = 3 / 16)
    (hA : ‖A‖ ^ 2 = 6 * (1 - 16 / 99 - 27 / 143)) (hZ : ⟪Z, A⟫ = 6 * c)
    (ho : ∀ r, ⟪A, B r⟫ = 0 ∧ ⟪Z, B r⟫ = 0)
    (hB : (∑ r, ‖B r‖ ^ 2) = 5 / 6 * (1 - 16 / 99 - 27 / 143) * ∑ i, q i ^ 2) :
    let X := A - (32 * c) • Z
    (∑ r, ‖h r • X + B r‖ ^ 2) ≤
      6 * (0.087 * (∑ r, h r ^ 2) + 0.091 * (∑ i, q i ^ 2)) := by
  intro X
  have hx : ‖X‖ ^ 2 ≤ 6 * 0.087 := by
    unfold X
    rw [norm_sub_sq_real, hA, real_inner_smul_right, real_inner_comm, hZ, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, hz]
    linarith only [hc]
  have he (r) : ‖h r • X + B r‖ ^ 2 = ‖X‖ ^ 2 * h r ^ 2 + ‖B r‖ ^ 2 := by
    have hi : ⟪X, B r⟫ = (0 : ℝ) := by
      unfold X
      rw [inner_sub_left, real_inner_smul_left, (ho r).1, (ho r).2, mul_zero, sub_zero]
    rw [norm_add_sq_real, real_inner_smul_left, hi, mul_zero, mul_zero, add_zero, norm_smul,
      mul_pow, Real.norm_eq_abs, sq_abs, mul_comm (h r ^ 2)]
  simp only [he, sum_add_distrib, ← mul_sum, hB]
  rw [mul_add, ← mul_assoc 6, ← mul_assoc 6]
  exact add_le_add (mul_le_mul_of_nonneg_right hx (sum_nonneg fun _ _ => sq_nonneg _))
    (mul_le_mul_of_nonneg_right (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))

end HarmonicMap
