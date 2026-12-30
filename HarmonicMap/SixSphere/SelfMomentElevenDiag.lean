module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
import HarmonicMap.SixSphere.SelfG8Moments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Diagonal cubic center in the quadratic estimate

III.3E.6, `main.tex` lines 13539–13560. Compute the squared norm
before symmetrization. The trace-free condition cancels one mixed
sum and bounds each squared entry by five sixths of the total.
-/

open Finset

public section

namespace HarmonicMap

private theorem moment_eleven_diag_row (i r : Fin 6) (x y : ℝ) :
    (∑ j, ((if i = j then x else 0) + (if j = r then y else 0)) ^ 2) =
      x ^ 2 + y ^ 2 + (if i = r then 2 * x * y else 0) := by
  have he (j : Fin 6) :
      ((if i = j then x else 0) + (if j = r then y else 0)) ^ 2 =
        (if i = j then x ^ 2 else 0) + (if j = r then y ^ 2 else 0) +
          (if i = j then (if j = r then 2 * x * y else 0) else 0) := by
    split_ifs <;> ring
  simp only [he, sum_add_distrib, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]

/-- The unsymmetrized tensor for the traceless part of the angular-one center in (M.11). -/
theorem self_moment_eleven_diag (t B : Fin 6 → ℝ) (hb : ∑ i, B i = 0) :
    let M := fun r i j => (if i = j then -10 * t r * B i else 0) +
      (if j = r then 8 * t i * B r + 10 * t i * B i else 0)
    (∑ r, ∑ i, ∑ j, (M r i j) ^ 2) ≤ 400 * (∑ i, t i ^ 2) * (∑ i, B i ^ 2) := by
  intro M
  have hr (r i) : (∑ j, (M r i j) ^ 2) =
      100 * (t r ^ 2 * B i ^ 2) + 64 * (t i ^ 2 * B r ^ 2) +
        160 * ((t i ^ 2 * B i) * B r) + 100 * (t i ^ 2 * B i ^ 2) -
        (if i = r then 360 * (t i ^ 2 * B i ^ 2) else 0) := by
    unfold M
    rw [moment_eleven_diag_row]
    split
    · subst r
      ring
    · ring
  have he : (∑ r, ∑ i, ∑ j, (M r i j) ^ 2) =
      164 * (∑ i, t i ^ 2) * (∑ i, B i ^ 2) + 240 * ∑ i, t i ^ 2 * B i ^ 2 := by
    rw [sum_comm]
    simp only [hr, sum_add_distrib, sum_sub_distrib, sum_ite_eq, mem_univ, ite_true,
      sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    simp only [← mul_sum, ← sum_mul, hb, mul_zero, sum_const_zero, add_zero]
    ring
  have hd := (self_g_eight_moments hb
    (show ∑ i, B i ^ 2 = 7 * ((∑ i, B i ^ 2) / 7) by ring)).2.2
  have hs := sum_le_sum (s := univ) fun i _ =>
    mul_le_mul_of_nonneg_left (hd i) (sq_nonneg (t i))
  rw [← sum_mul] at hs
  rw [he]
  have hn : 0 ≤ ∑ i, t i ^ 2 * B i ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
  linarith only [hs, hn]

end HarmonicMap
