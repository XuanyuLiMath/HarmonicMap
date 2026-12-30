module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The strong diagonal coefficient in the even quadratic bound

III.3C.4, `main.tex` lines 12655–12684. The net coefficient of the
mean deviation is positive. At its lower endpoint, the squared spread
is bounded by the chord joining zero and 0.243.
-/

public section

namespace HarmonicMap

/-- The two endpoint payments for the trace-free strong diagonal interpolate linearly. -/
theorem self_even_ten_diagonal {m ℓ d q r : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hd : 38.18 ≤ d) (hd' : d ≤ 41.34)
    (hq : 49.47 ≤ q) (hq' : q ≤ 49.48) (hr : -0.48 * (m / 0.243) ≤ r) :
    let K := 27.636 + 20.5 * m
    let k := (2 : ℝ) / 143
    let w := (4 : ℝ) / 143 - 2 / 63 + 16 / 847
    let h' := (24 : ℝ) / 143 - 16 / 121
    23.4 * (1 - m / 0.243) + 13.08 * (m / 0.243) ≤
      9.8563 + 12.293 * ((7 - ℓ) / 6 + r) + 276 / (77 * 6) + 72 / 11 * r -
      (k * (7 * d ^ 2 / 6 + 7 * m ^ 2 * q ^ 2) + w * 7 * m ^ 2 * q ^ 2 +
        h' * (d ^ 2 / 36 + d * q / 3 * r + q ^ 2 * (35 / 6) * m ^ 2)) / K := by
  intro K k w h'
  have hK : 0 < K := by unfold K; positivity
  have hd₀ : 0 ≤ d := by linarith only [hd]
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hdq := mul_le_mul hd hq (by norm_num) hd₀
  have hdq' := mul_le_mul hd' hq' hq₀ (by norm_num)
  have hcoef : 0 ≤ (12.293 + 72 / 11) * K - h' * (d * q / 3) := by
    unfold K h'
    linarith only [hm, hdq']
  have hmove := mul_le_mul_of_nonneg_right hr hcoef
  have hlK := mul_le_mul (le_refl K) hl' hl hK.le
  have hd₂ := pow_le_pow_left₀ hd₀ hd' 2
  have hmq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq₀ hq' 2) (sq_nonneg m)
  have hm₂ := mul_le_mul_of_nonneg_left hm' hm
  have hmdq := mul_le_mul_of_nonneg_right hdq hm
  rw [le_sub_comm, div_le_iff₀ hK]
  unfold K at hlK hmove ⊢
  unfold h' at hmove ⊢
  unfold k w
  have ht : m / 0.243 = 1000 / 243 * m := by
    rw [div_eq_iff (by norm_num)]
    ring
  rw [ht] at hmove ⊢
  linarith only [hmove, hlK, hd₂, hmq, hm₂, hmdq, hm']

end HarmonicMap
