module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pointwise operator bound for the skew correction

III.3A, `main.tex` lines 11982–11994. Center the diagonal at the
midpoint of its spectral interval. The resulting skew operator is
the difference of two rank-one operators.
-/

open Finset

public section

namespace HarmonicMap

private theorem re_skew {a : Fin 6 → ℝ} (ha : ∑ i, a i ^ 2 ≤ 1) (b y : Fin 6 → ℝ) :
    let A := ∑ i, a i * y i
    let B := ∑ i, b i * y i
    (∑ i, (A * b i - B * a i) ^ 2) ≤ (∑ i, b i ^ 2) * ∑ i, y i ^ 2 := by
  intro A B
  let C := ∑ i, b i * a i
  let z := fun i => y i - A * a i
  have hz : ∑ i, z i ^ 2 ≤ (∑ i, y i ^ 2) - A ^ 2 := by
    have he (i) : z i ^ 2 = y i ^ 2 - 2 * A * (a i * y i) + A ^ 2 * a i ^ 2 := by
      unfold z
      ring
    simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    unfold A
    linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (∑ i, a i * y i))]
  have hb : ∑ i, b i * z i = B - A * C := by
    unfold B C z
    simp only [mul_sub, mul_left_comm (b _) A, sum_sub_distrib, ← mul_sum]
  have hcs := (sum_mul_sq_le_sq_mul_sq univ b z).trans
    (mul_le_mul_of_nonneg_left hz (sum_nonneg fun _ _ => sq_nonneg _))
  rw [hb] at hcs
  have he (i) : (A * b i - B * a i) ^ 2 =
      A ^ 2 * b i ^ 2 - 2 * A * B * (b i * a i) + B ^ 2 * a i ^ 2 := by ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  unfold C at hcs
  linarith only [hcs, mul_le_mul_of_nonneg_left ha (sq_nonneg B),
    sq_nonneg (A * ∑ i, b i * a i)]

/-- The squared operator norm is bounded by one quarter of the squared
spectral diameter on the six strong axes. -/
theorem self_re_operator {δ a : Fin 6 → ℝ} {v : ℝ} (hv : 0 ≤ v)
    (hd : ∀ i k, (δ i - δ k) ^ 2 ≤ 14 * v) (ha : ∑ i, a i ^ 2 ≤ 1) (y : Fin 6 → ℝ) :
    (∑ r, (∑ i, (δ r - δ i) * a r * a i * y i) ^ 2) ≤ 7 / 2 * v * ∑ i, y i ^ 2 := by
  obtain ⟨p, -, hp⟩ := exists_min_image univ δ univ_nonempty
  obtain ⟨q, -, hq⟩ := exists_max_image univ δ univ_nonempty
  let m := (δ p + δ q) / 2
  let b := fun i => (δ i - m) * a i
  have hb : ∑ i, b i ^ 2 ≤ 7 / 2 * v := by
    refine le_trans ?_ (mul_le_of_le_one_right (by linarith only [hv] : 0 ≤ 7 / 2 * v) ha)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold b
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    unfold m
    linarith only [hd p q, mul_nonneg (sub_nonneg.mpr (hp i (mem_univ i)))
      (sub_nonneg.mpr (hq i (mem_univ i)))]
  have he (r) : ∑ i, (δ r - δ i) * a r * a i * y i =
      (∑ i, a i * y i) * b r - (∑ i, b i * y i) * a r := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by unfold b; ring
  simp_rw [he]
  exact (re_skew ha b y).trans
    (mul_le_mul_of_nonneg_right hb (sum_nonneg fun _ _ => sq_nonneg _))

end HarmonicMap
