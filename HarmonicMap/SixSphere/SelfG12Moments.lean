module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation on six axes for (G12)

III.1.20, `main.tex` lines 8930–8955. The cubic and reciprocal moments
have a common interpolation remainder at .53 and the double node b.
The upper bound on each axis controls the loss in the reciprocal moment.
-/

open Finset

public section

namespace HarmonicMap

/-- Stated once for its uses here and in `SelfEAMoments`. -/
theorem self_g_twelve_moment_bound {P I P₀ I₀ A : ℝ} (hA : 0 < A) (hI : 0 ≤ I₀)
    (hm : A * I₀ ≤ P₀) (hl : P₀ ≤ P) (hh : P - P₀ ≤ A * (I₀ - I)) :
    P * I ≤ P₀ * I₀ := by
  have hd := nonneg_of_mul_nonneg_right ((sub_nonneg.mpr hl).trans hh) hA
  linarith only [mul_le_mul_of_nonneg_right hh hI, mul_le_mul_of_nonneg_right (hm.trans hl) hd]

/-- The two-point comparison bounds the product of the third and reciprocal
moments when its moment ratio dominates the interpolation error factor. -/
theorem self_g_twelve_moments {x : Fin 6 → ℝ} {y V b : ℝ}
    (hx : ∀ i, 0.53 ≤ x i ∧ x i ≤ 1.89) (hs : ∑ i, x i = 6 * y)
    (hv : ∑ i, (x i - y) ^ 2 = 6 * V) (hy : 0 < y) (hV : 0 ≤ V)
    (hb : 0 < b) (hbV : V = (y - 0.53) * (b - y)) :
    let P := y ^ 3 + V * (y + 0.53 + b)
    let I := (1 + V / (0.53 * b)) / y
    (0.53 * b ^ 2 * 1.89) * I ≤ P →
      (∑ i, x i ^ 3) * (∑ i, 1 / x i) ≤ 6 * P * (6 * I) := by
  intro P I hm
  have hx₀ (i) : 0 < x i := lt_of_lt_of_le (by norm_num) (hx i).1
  have hs₂ : ∑ i, x i ^ 2 = 6 * (y ^ 2 + V) := by
    have he (i) : (x i - y) ^ 2 = x i ^ 2 - 2 * y * x i + y ^ 2 := by ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, hs, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hv
    linarith only [hv]
  have quad (a c d : ℝ) : ∑ i, (a * x i ^ 2 + c * x i + d) =
      6 * (a * (y ^ 2 + V) + c * y + d) := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, hs₂, hs, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  let S := fun z : ℝ => (z - 0.53) * (z - b) ^ 2
  have hS (i) : 0 ≤ S (x i) := mul_nonneg (sub_nonneg.mpr (hx i).1) (sq_nonneg _)
  have hP : (∑ i, x i ^ 3) - 6 * P = ∑ i, S (x i) := by
    have he (i) : x i ^ 3 - S (x i) =
        (0.53 + 2 * b) * x i ^ 2 + (-(2 * 0.53 * b + b ^ 2)) * x i + 0.53 * b ^ 2 := by
      unfold S
      ring
    have h := sum_congr (show (univ : Finset (Fin 6)) = univ from rfl) fun i _ => he i
    rw [sum_sub_distrib, quad, hbV] at h
    unfold P
    rw [hbV]
    linarith only [h]
  have hI : (∑ i, S (x i) / x i) = 0.53 * b ^ 2 * (6 * I - ∑ i, 1 / x i) := by
    have he (i) : S (x i) / x i + 0.53 * b ^ 2 * (1 / x i) =
        1 * x i ^ 2 + (-(0.53 + 2 * b)) * x i + (b ^ 2 + 2 * 0.53 * b) := by
      have hi := hx₀ i
      unfold S
      field_simp
      ring
    have h := sum_congr (show (univ : Finset (Fin 6)) = univ from rfl) fun i _ => he i
    rw [sum_add_distrib, ← mul_sum, quad] at h
    have hi : 0.53 * b ^ 2 * I =
        y ^ 2 + V - (0.53 + 2 * b) * y + (b ^ 2 + 2 * 0.53 * b) := by
      unfold I
      rw [hbV]
      field_simp
      ring
    linarith only [h, hi]
  refine self_g_twelve_moment_bound (A := 0.53 * b ^ 2 * 1.89) (by positivity)
    (by unfold I; positivity) (by linarith only [hm]) ?_ ?_
  · rw [← sub_nonneg, hP]
    exact sum_nonneg fun i _ => hS i
  · rw [hP, mul_right_comm (0.53 * b ^ 2), ← hI, sum_mul]
    refine sum_le_sum fun i _ => ?_
    exact (div_mul_cancel₀ _ (hx₀ i).ne').symm.le.trans
      (mul_le_mul_of_nonneg_left (hx i).2 (div_nonneg (hS i) (hx₀ i).le))

end HarmonicMap
