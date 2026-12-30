module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trace pairings on the diagonal block

III.5A.2–3 of `main.tex`. Complete the square in the trace variable
with the spread factor on the trace in (AK1) and on the diagonal
norm in (AK2). Neither estimate requires division by the spread.
-/

public section

namespace HarmonicMap

private theorem ak_spend_bound {p K d a c C : ℝ}
    (hp : 0 ≤ p) (hK : 0 ≤ K) (hK' : K ≤ 7.114 * p)
    (hd : 0 ≤ d) (ha : |a| ≤ K * d) (hc : 0 ≤ c) (hc' : c * 7.114 ≤ C) (h : ℝ) :
    c * h * a ≤ C * p * |h| * d := by
  have hk : c * K ≤ C * p := by
    linarith only [mul_le_mul le_rfl hK' hK hc, mul_le_mul_of_nonneg_right hc' hp]
  calc
    c * h * a ≤ |c * h * a| := le_abs_self _
    _ = c * |h| * |a| := by rw [abs_mul, abs_mul, abs_of_nonneg hc]
    _ ≤ c * |h| * (K * d) := mul_le_mul_of_nonneg_left ha (by positivity)
    _ = c * K * |h| * d := by ring
    _ ≤ C * p * |h| * d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (abs_nonneg _)) hd

/-- The trace pairing costs at most 1.944 on the odd diagonal in (AK1). -/
theorem self_ak_spend_odd {p K t d a : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hK' : K ≤ 7.114 * p) (ht : 0 ≤ t) (ht' : t ≤ 26.775) (hd : 0 ≤ d)
    (ha : |a| ≤ K * d) (h : ℝ) :
    (1 + 0.75 * t / 155) * h * a ≤ 8.31 * p ^ 2 * h ^ 2 + 1.944 * d ^ 2 := by
  refine (ak_spend_bound (c := 1 + 0.75 * t / 155) (C := 8.036) hp hK hK' hd ha (by positivity)
    (by linarith only [ht']) h).trans ?_
  rw [← sq_abs h]
  linarith only [sq_nonneg (2 * 8.31 * p * |h| - 8.036 * d), sq_nonneg d]

/-- The trace pairing costs at most 6.81 times squared spread on the even diagonal. -/
theorem self_ak_spend_even {p K t d a : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hK' : K ≤ 7.114 * p) (ht : 0 ≤ t) (ht' : t ≤ 26.775) (hd : 0 ≤ d)
    (ha : |a| ≤ K * d) (h : ℝ) :
    (1 + 0.005 * t) * h * a ≤ (3.075 - 0.684) * h ^ 2 + 6.81 * p ^ 2 * d ^ 2 := by
  refine (ak_spend_bound (c := 1 + 0.005 * t) (C := 8.067) hp hK hK' hd ha (by positivity)
    (by linarith only [ht']) h).trans ?_
  rw [← sq_abs h]
  linarith only [sq_nonneg (2 * (3.075 - 0.684) * |h| - 8.067 * p * d), sq_nonneg (p * d)]

private theorem ak_diagonal_bound {p K m c C d : ℝ}
    (hp : 0 ≤ p) (hK : 0 ≤ K) (hK' : K ≤ 7.114 * p)
    (hm : |m| ≤ Real.sqrt 0.8 * K * d ^ 2) (hc : 0 ≤ c) (hc' : c * 0.8945 * 7.114 ≤ C) :
    -(C * p * d ^ 2) ≤ c * m := by
  have hs : Real.sqrt 0.8 ≤ 0.8945 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hk : c * (Real.sqrt 0.8 * K) ≤ C * p := by
    have he := mul_le_mul hs hK' hK (by norm_num)
    linarith only [mul_le_mul_of_nonneg_left he hc, mul_le_mul_of_nonneg_right hc' hp]
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg d),
    mul_le_mul_of_nonneg_left ((neg_le_abs m).trans hm) hc]

/-- Combined diagonal and trace contribution in the radially odd case. -/
theorem self_ak_diagonal_odd {p K t d a m : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hK' : K ≤ 7.114 * p) (ht : 0 ≤ t) (ht' : t ≤ 26.775) (hd : 0 ≤ d)
    (ha : |a| ≤ K * d) (hm : |m| ≤ Real.sqrt 0.8 * K * d ^ 2) (h : ℝ) :
    -(6.70 * p + 1.944) * d ^ 2 - 8.31 * p ^ 2 * h ^ 2 ≤
      (1 + 0.3 * t / 155) * m - (1 + 0.75 * t / 155) * h * a := by
  have h₁ := ak_diagonal_bound (c := 1 + 0.3 * t / 155) (C := 6.70)
    hp hK hK' hm (by positivity) (by linarith only [ht'])
  linarith only [h₁, self_ak_spend_odd hp hK hK' ht ht' hd ha h]

/-- Combined diagonal and trace contribution in the radially even case. -/
theorem self_ak_diagonal_even {p K t d a m : ℝ} (hp : 0 ≤ p) (hK : 0 ≤ K)
    (hK' : K ≤ 7.114 * p) (ht : 0 ≤ t) (ht' : t ≤ 26.775) (hd : 0 ≤ d)
    (ha : |a| ≤ K * d) (hm : |m| ≤ Real.sqrt 0.8 * K * d ^ 2) (h : ℝ) :
    -(6.706 * p + 6.81 * p ^ 2) * d ^ 2 - (3.075 - 0.684) * h ^ 2 ≤
      (1 + 0.002 * t) * m - (1 + 0.005 * t) * h * a := by
  have h₁ := ak_diagonal_bound (c := 1 + 0.002 * t) (C := 6.706)
    hp hK hK' hm (by positivity) (by linarith only [ht'])
  linarith only [h₁, self_ak_spend_even hp hK hK' ht ht' hd ha h]

end HarmonicMap
