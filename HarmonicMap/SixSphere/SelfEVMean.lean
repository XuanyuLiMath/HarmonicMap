module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The weak mean quadratic

III.6A.2 of `main.tex`. The denominator is uniformly positive.
A single square in the absolute coordinates handles
both signs of the product of the two moments.
-/

public section

namespace HarmonicMap

private theorem ev_mean_square (x y : ℝ) :
    (2.685 * x + 8.5 * y) ^ 2 ≤
      (1.5 * (0.90 * x ^ 2 + 3.38 * y ^ 2 - 23 * y * x / 14) + 32.5 * y ^ 2) * 9.33 := by
  linarith only [sq_nonneg (x - 7.4 * y), sq_nonneg x, sq_nonneg y]

private theorem ev_mean_loss (B μ : ℝ) {d : ℝ} (hd : 9.33 ≤ d) :
    let Q := 0.90 * B ^ 2 + 3.38 * μ ^ 2 - 23 * μ * B / 14
    0 ≤ Q ∧ (2.685 * |B| + 8.5 * |μ|) ^ 2 ≤ (1.5 * Q + 32.5 * μ ^ 2) * d := by
  intro Q
  have hq : 0 ≤ Q := by
    unfold Q
    linarith only [sq_nonneg (B - μ), sq_nonneg B, sq_nonneg μ]
  have hm := ev_mean_square |B| |μ|
  rw [sq_abs, sq_abs] at hm
  refine ⟨hq, hm.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 1.5 * Q + 32.5 * μ ^ 2 by positivity)))⟩
  have hc := le_abs_self (μ * B)
  rw [abs_mul] at hc
  unfold Q
  linarith only [hc]

/-- The weak part of the mean form supplies the two diagonal terms in (EV15). -/
theorem self_ev_mean (B μ ℓ : ℝ) {v a : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.059)
    (ha : 0 ≤ a) :
    let m := Real.sqrt v
    let t := a / (1 - m)
    let Q := 0.90 * B ^ 2 + 3.38 * μ ^ 2 - 23 * μ * B / 14
    let P := (3.38 + 32.5 * v + 6.72 * ℓ) * |μ| ^ 2 + (0.90 + 2.8125 * ℓ) * |B| ^ 2 -
      23 / 14 * (μ * B) - v * (2.685 * |B| + 8.5 * |μ|) ^ 2 / (23.4 - 51.1 * m - 1.644)
    a * (1 + 0.83 * m) * Q + t * ℓ * (2.8125 * B ^ 2 + 6.72 * μ ^ 2) ≤ t * P := by
  intro m t Q P
  have hm : 0 ≤ m := Real.sqrt_nonneg _
  have hm₂ : m ^ 2 = v := Real.sq_sqrt hv
  have hm' : m ≤ 0.243 := (sq_le_sq₀ hm (by norm_num)).mp (by linarith only [hm₂, hv'])
  have hm₁ : 0 < 1 - m := by linarith only [hm']
  have ht : 0 ≤ t := div_nonneg ha hm₁.le
  let d := 23.4 - 51.1 * m - 1.644
  have hd : 9.33 ≤ d := by unfold d; linarith only [hm']
  have hd' : 0 < d := lt_of_lt_of_le (by norm_num) hd
  obtain ⟨hq, hL⟩ := ev_mean_loss B μ hd
  have h : v * (2.685 * |B| + 8.5 * |μ|) ^ 2 / d ≤ v * (1.5 * Q + 32.5 * μ ^ 2) := by
    rw [div_le_iff₀ hd', mul_assoc v]
    exact mul_le_mul_of_nonneg_left hL hv
  have hP : (1 - 1.5 * v) * Q + ℓ * (2.8125 * B ^ 2 + 6.72 * μ ^ 2) ≤ P := by
    unfold P
    rw [sq_abs, sq_abs]
    unfold d Q at h
    unfold Q
    linarith only [h]
  have hs : a * (1 + 0.83 * m) ≤ t * (1 - 1.5 * v) := by
    have hk : (1 + 0.83 * m) * (1 - m) ≤ 1 - 1.5 * v := by
      linarith only [hm₂, mul_le_mul_of_nonneg_left hm' hm, hm]
    unfold t
    rw [div_mul_eq_mul_div, le_div_iff₀ hm₁, mul_assoc]
    exact mul_le_mul_of_nonneg_left hk ha
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hP ht)
  change 0 ≤ Q at hq
  linarith only [mul_le_mul_of_nonneg_right hs hq]

end HarmonicMap
