module

public import Mathlib.Analysis.Real.Sqrt
import HarmonicMap.SixSphere.SelfEvenPriceExpand
import HarmonicMap.SixSphere.SelfEvenTenDeviation
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uncharged diagonal estimate for (M.2)

III.3E.2, `main.tex` lines 13134–13200. Use the trace-free diagonal
deviation estimate on the pure term and Cauchy–Schwarz on the mixed term.
-/

open Finset

public section

namespace HarmonicMap

/-- Diagonal contribution to the degree-two form before the fourth projection cost. -/
theorem self_moment_two_diagonal (δ f : Fin 6 → ℝ) {m ℓ : ℝ}
    (hm : 0 ≤ m) (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hδ : ∑ i, δ i = 0)
    (h₂ : ∑ i, δ i ^ 2 = 7 * m ^ 2) (hf : ∑ i, f i = 0) (a : ℝ) :
    let A := 9.8563 + 12.293 * ((7 - ℓ) / 6) + 46 / 77
    let B : ℝ := 12.293 + 72 / 11
    let W := 9.8563 + 12.293 * ℓ - 276 / 77
    let F := ∑ i, f i ^ 2
    (8.916 + 10.24 * ℓ) * (42 * a ^ 2) + (23.4 - 51.1 * m) * F -
      15.4 * m * (Real.sqrt 42 * |a|) * Real.sqrt F ≤
      (∑ i, (A + B * δ i) * (f i - a) ^ 2) + W * (6 * a) ^ 2 := by
  intro A B W F
  have hF : 0 ≤ F := sum_nonneg fun _ _ => sq_nonneg _
  have hz : 42 * (8.916 + 10.24 * ℓ) ≤ 6 * A + 36 * W := by
    unfold A W
    linarith only [hl]
  have hd : (23.4 - 51.1 * m) * F ≤ ∑ i, (A + B * δ i) * f i ^ 2 := by
    have ht := (abs_le.mp (self_even_ten_deviation hm hδ h₂ hf).1).1
    have he : (∑ i, (A + B * δ i) * f i ^ 2) = A * F + B * ∑ i, δ i * f i ^ 2 := by
      simp only [add_mul, mul_assoc, sum_add_distrib, ← mul_sum, F]
    rw [he]
    change -(0.48 * (m / 0.243) * F) ≤ _ at ht
    rw [show m / 0.243 = m * 1000 / 243 by
      rw [show (0.243 : ℝ) = 243 / 1000 by norm_num, div_div_eq_mul_div]] at ht
    unfold A B
    linarith only [ht, hF, mul_nonneg hm hF, mul_le_mul_of_nonneg_right hl' hF]
  have hs : |∑ i, δ i * f i| ≤ Real.sqrt 7 * m * Real.sqrt F := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hF, ← h₂]
    exact sum_mul_sq_le_sq_mul_sq univ δ f
  have hB : 0 ≤ B := by unfold B; positivity
  have hb : 2 * B * Real.sqrt 7 ≤ 15.4 * Real.sqrt 42 := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow 15.4, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    unfold B
    norm_num
  have hc : |2 * a * (-B * ∑ i, δ i * f i)| ≤ 15.4 * m * (Real.sqrt 42 * |a|) * Real.sqrt F := by
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg hB,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs hB)
      (show 0 ≤ 2 * |a| by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_right hb (show 0 ≤ m * |a| * Real.sqrt F by positivity)]
  have he := self_even_price_expand hδ h₂ hf A B 0 W a 0 0 0 1
  simp only [mul_zero, zero_mul, zero_div, add_zero, sub_zero] at he
  rw [he]
  linarith only [mul_le_mul_of_nonneg_right hz (sq_nonneg a), hd, (abs_le.mp hc).1]

end HarmonicMap
