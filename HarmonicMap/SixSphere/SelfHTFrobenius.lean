module

public import HarmonicMap.Defs.SelfBlock
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Frobenius comparison with a weighted last column

III.5B.3 of `main.tex`. Scale the lowering input by the square root of 5/8.
In the squared bound this multiplies precisely the last entry by 8/5.
-/

open Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem ht_inner_sq (x y : E) :
    ⟪x, y⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [sq]
  simpa only [real_inner_self_eq_norm_sq] using real_inner_mul_inner_self_le x y

private theorem ht_weighted_inputs (x y : Fin 3 → E) :
    ⟪x 0, y 0⟫ ^ 2 + ⟪x 0, y 1⟫ ^ 2 + ⟪x 0, y 2⟫ ^ 2 +
      ⟪x 1, y 1⟫ ^ 2 + ⟪x 1, y 2⟫ ^ 2 + 0.625 * ⟪x 2, y 2⟫ ^ 2 ≤
      (selfBlockMass x - 0.375 * ‖x 2‖ ^ 2) * selfBlockMass y := by
  unfold selfBlockMass
  linarith only [ht_inner_sq (x 0) (y 0), ht_inner_sq (x 0) (y 1), ht_inner_sq (x 0) (y 2),
    ht_inner_sq (x 1) (y 1), ht_inner_sq (x 1) (y 2), ht_inner_sq (x 2) (y 2),
    mul_nonneg (sq_nonneg ‖x 1‖) (sq_nonneg ‖y 0‖),
    mul_nonneg (sq_nonneg ‖x 2‖) (sq_nonneg ‖y 0‖),
    mul_nonneg (sq_nonneg ‖x 2‖) (sq_nonneg ‖y 1‖)]

private theorem ht_weighted_cauchy (a b d c e f u v w l m n : ℝ) :
    (a * u + b * v + d * w + c * l + e * m + f * n) ^ 2 ≤
      (a ^ 2 + b ^ 2 + d ^ 2 + c ^ 2 + e ^ 2 + 1.6 * f ^ 2) *
        (u ^ 2 + v ^ 2 + w ^ 2 + l ^ 2 + m ^ 2 + 0.625 * n ^ 2) := by
  have hs : Real.sqrt 1.6 * Real.sqrt 0.625 = 1 := by
    rw [← Real.sqrt_mul (by norm_num)]
    norm_num
  have h := sum_mul_sq_le_sq_mul_sq univ
    ![a, b, d, c, e, Real.sqrt 1.6 * f] ![u, v, w, l, m, Real.sqrt 0.625 * n]
  have hx : (a * u + (b * v + (d * w + (c * l + (e * m +
        Real.sqrt 1.6 * f * (Real.sqrt 0.625 * n)))))) ^ 2 ≤
      (a ^ 2 + (b ^ 2 + (d ^ 2 + (c ^ 2 + (e ^ 2 + 1.6 * f ^ 2))))) *
        (u ^ 2 + (v ^ 2 + (w ^ 2 + (l ^ 2 + (m ^ 2 + 0.625 * n ^ 2))))) := by
    simpa [Fin.sum_univ_succ, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1.6),
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 0.625)] using h
  rw [mul_mul_mul_comm (Real.sqrt 1.6) f, hs, one_mul] at hx
  simpa only [add_assoc] using hx

/-- The six entries of (TM), with last column scaled as in (HT4). -/
theorem self_ht_frobenius (a b d c e f : ℝ) (x y : Fin 3 → E) :
    (a * ⟪x 0, y 0⟫ + b * ⟪x 0, y 1⟫ + d * ⟪x 0, y 2⟫ +
      c * ⟪x 1, y 1⟫ + e * ⟪x 1, y 2⟫ + f * ⟪x 2, y 2⟫) ^ 2 ≤
      (a ^ 2 + b ^ 2 + d ^ 2 + c ^ 2 + e ^ 2 + 1.6 * f ^ 2) *
        ((selfBlockMass x - 0.375 * ‖x 2‖ ^ 2) * selfBlockMass y) := by
  exact (ht_weighted_cauchy a b d c e f _ _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_left (ht_weighted_inputs x y) (by positivity))

end HarmonicMap
