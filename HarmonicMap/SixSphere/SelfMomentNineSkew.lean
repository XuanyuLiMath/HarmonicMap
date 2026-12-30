module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The skew and scalar terms in the adjacent pairing

III.3E.5, `main.tex` lines 13373–13390. Removing the component
of t along z preserves the skew operator and saves enough squared
mass to include the scalar term. The two outputs are orthogonal.
-/

open Finset

public section

namespace HarmonicMap

private theorem moment_nine_residual {a : Fin 6 → ℝ} (ha : ∑ i, a i ^ 2 ≤ 1)
    (y : Fin 6 → ℝ) :
    let A := ∑ i, a i * y i
    ∑ i, (y i - A * a i) ^ 2 ≤ (∑ i, y i ^ 2) - A ^ 2 := by
  intro A
  have he (i) : (y i - A * a i) ^ 2 = y i ^ 2 - 2 * A * (a i * y i) + A ^ 2 * a i ^ 2 := by
    ring
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  unfold A
  linarith only [mul_le_mul_of_nonneg_left ha (sq_nonneg (∑ i, a i * y i))]

-- The rank-two estimate from `SelfREOperator.re_skew`, with the residual bound shared above.
private theorem moment_nine_rank_two {a : Fin 6 → ℝ} (ha : ∑ i, a i ^ 2 ≤ 1)
    (b y : Fin 6 → ℝ) :
    let A := ∑ i, a i * y i
    let B := ∑ i, b i * y i
    (∑ i, (A * b i - B * a i) ^ 2) ≤ (∑ i, b i ^ 2) * ∑ i, y i ^ 2 := by
  intro A B
  let C := ∑ i, b i * a i
  let z := fun i => y i - A * a i
  have hz : ∑ i, z i ^ 2 ≤ (∑ i, y i ^ 2) - A ^ 2 := moment_nine_residual ha y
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

/-- Pointwise squared norm bound for the skew term combined with the scalar term in (M.9). -/
theorem self_moment_nine_skew {z : Fin 6 → ℝ} (hz : ∑ i, z i ^ 2 ≤ 1)
    (t y : Fin 6 → ℝ) {g : ℝ} (hg : 64 ≤ g ^ 2) :
    let T := ∑ i, t i * y i
    let Z := ∑ i, z i * y i
    let c := ∑ i, z i * t i
    ∑ i, (g * (z i * T - t i * Z) + 8 * c * y i) ^ 2 ≤
      g ^ 2 * (∑ i, t i ^ 2) * (∑ i, y i ^ 2) := by
  intro T Z c
  let b := fun i => t i - c * z i
  let S := fun i => z i * T - t i * Z
  have hy : 0 ≤ ∑ i, y i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hb : ∑ i, b i ^ 2 ≤ (∑ i, t i ^ 2) - c ^ 2 := moment_nine_residual hz t
  have hB : ∑ i, b i * y i = T - c * Z := by
    simp only [b, T, Z, sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum]
  have hs : ∑ i, S i ^ 2 ≤ ((∑ i, t i ^ 2) - c ^ 2) * ∑ i, y i ^ 2 := by
    refine le_trans ?_ ((moment_nine_rank_two hz b y).trans (mul_le_mul_of_nonneg_right hb hy))
    refine le_of_eq (sum_congr rfl fun i _ => ?_)
    rw [hB]
    unfold S b Z
    ring
  have ho : ∑ i, S i * y i = 0 := by
    have he (i) : S i * y i = T * (z i * y i) - Z * (t i * y i) := by unfold S; ring
    simp only [he, sum_sub_distrib, ← mul_sum]
    unfold Z T
    ring
  have he (i) : (g * (z i * T - t i * Z) + 8 * c * y i) ^ 2 =
      g ^ 2 * S i ^ 2 + 16 * g * c * (S i * y i) + 64 * c ^ 2 * y i ^ 2 := by
    unfold S
    ring
  simp only [he, sum_add_distrib, ← mul_sum, ho, mul_zero, add_zero]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg g),
    mul_le_mul_of_nonneg_right hg (mul_nonneg (sq_nonneg c) hy)]

end HarmonicMap
