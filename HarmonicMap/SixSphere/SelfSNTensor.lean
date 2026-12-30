module

public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Cancellation in the adjacent tensor estimate

III.3A, `main.tex` lines 11957–11990. For each pair of tensor indices,
the mixed terms in the two output rows cancel by skew-symmetry. This
gives the full squared norm before projecting in (SN1).
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The unprojected tensor in (SN1) has an exact row-weighted squared norm. -/
theorem self_sn_tensor (D b : Fin 7 → Fin 7 → ℝ) (hb : ∀ i j, b i j = -b j i)
    (h : ℝ) (V : Fin 7 → E) :
    let Q := fun r p q : Fin 7 => D p q • V r - (h / 2) •
      ((if q = r then b p r • V p else 0) + (if p = r then b q r • V q else 0))
    (∑ r, ∑ p, ∑ q, ‖Q r p q‖ ^ 2) =
      ∑ i, ((∑ p, ∑ q, D p q ^ 2) + h ^ 2 / 2 * (∑ j, b i j ^ 2)) * ‖V i‖ ^ 2 := by
  intro Q
  let F := fun i j => b i j ^ 2 * ‖V i‖ ^ 2
  let A := fun (d : ℝ) i j => h ^ 2 / 4 * F i j - h * d * b i j * ⟪V j, V i⟫
  have hz (i) : b i i = 0 := CharZero.eq_neg_self_iff.mp (hb i i)
  have he (r p q : Fin 7) : ‖Q r p q‖ ^ 2 = D p q ^ 2 * ‖V r‖ ^ 2 +
      (if q = r then A (D p q) p q else 0) + (if p = r then A (D p q) q p else 0) := by
    unfold Q A F
    split_ifs with hq hp hp
    · subst q p
      simp [hz, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    · subst q
      rw [add_zero]
      simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    · subst p
      rw [zero_add]
      simp only [norm_sub_sq_real, real_inner_smul_left, real_inner_smul_right,
        norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      ring
    · simp [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  calc
    _ = ∑ p, ∑ q, ∑ r, ‖Q r p q‖ ^ 2 := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ = ∑ p, ∑ q, (D p q ^ 2 * (∑ r, ‖V r‖ ^ 2) + h ^ 2 / 4 * (F p q + F q p)) := by
      refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
      simp only [he, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ite_true]
      unfold A
      rw [hb q p, real_inner_comm (V p) (V q)]
      ring
    _ = _ := by
      have hs : (∑ p, ∑ q, F q p) = ∑ p, ∑ q, F p q := sum_comm
      simp only [sum_add_distrib, ← mul_sum]
      rw [hs]
      unfold F
      simp only [add_mul, sum_add_distrib, mul_assoc (h ^ 2 / 2), ← sum_mul, ← mul_sum]
      ring

end HarmonicMap
