module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The cost of the weak average

III.6A.2 of `main.tex`. Bound (WH8) by a square and use
the ratio of the strong quadratic weights in (EV15).
-/

public section

namespace HarmonicMap

/-- Only 1.57 units of the weak mean coefficient are needed for (WH8). -/
theorem self_ev_loss (B V : ℝ) {g σ : ℝ} (hs : 0 ≤ σ) (hs' : σ ≤ 0.60 * g) :
    σ / (1 + 0.53 * σ) * (Real.sqrt 0.8 * |B| + Real.sqrt 0.83 * |V|) ^ 2 ≤
      0.48 * g * B ^ 2 + 1.57 * V ^ 2 := by
  let x := Real.sqrt 0.8 * |B|
  let y := Real.sqrt 0.83 * |V|
  have hx : x ^ 2 = 0.8 * B ^ 2 := by
    unfold x
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
  have hy : y ^ 2 = 0.83 * V ^ 2 := by
    unfold y
    rw [mul_pow, Real.sq_sqrt (by norm_num), sq_abs]
  have h : σ / (1 + 0.53 * σ) * (x + y) ^ 2 ≤ σ * x ^ 2 + 100 / 53 * y ^ 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith only [sq_nonneg (0.53 * σ * x - y)]
  refine h.trans ?_
  rw [hx, hy]
  linarith only [mul_le_mul_of_nonneg_right hs' (sq_nonneg B), sq_nonneg V]

/-- Splitting off g times the weak quadratic in (EV15). -/
theorem self_ev_round (B μ : ℝ) {g : ℝ} (hg : 0 ≤ g) :
    let V := μ + 0.2 * B
    let Q := 0.90 * B ^ 2 + 3.38 * μ ^ 2 - 23 * μ * B / 14
    let P := 0.30 * B ^ 2 - 1.14 * B * V + 1.65 * V ^ 2
    g * (0.5837 * B ^ 2 - 1.855 * B * V + 1.73 * V ^ 2) - 0.0002 * g * |B * V| ≤
      g * Q - g * P - 0.48 * g * B ^ 2 := by
  intro V Q P
  have he : μ = V - 0.2 * B := by unfold V; ring
  unfold Q P
  rw [he]
  linarith only [mul_nonneg hg (sq_nonneg B), mul_nonneg hg (abs_nonneg (B * V)),
    mul_le_mul_of_nonneg_left (neg_le_abs (B * V)) hg]

end HarmonicMap
