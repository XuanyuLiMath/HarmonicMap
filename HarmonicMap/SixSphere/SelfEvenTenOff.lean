module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The strong off-diagonal coefficient in (RE10)

III.3C.4, `main.tex` lines 12655–12698. Split the mean deviation into
its lower endpoint and a nonnegative excess. The two bounds on the
product of the weights then give an upper bound on the projection cost.
After clearing the denominator the remaining comparison uses the chord
of the square on the permitted interval.
-/

public section

namespace HarmonicMap

private theorem even_ten_off_numerator {m d q r : ℝ} (hm : 0 ≤ m)
    (hd : 38.18 ≤ d) (hd' : d ≤ 41.34) (hq : 49.47 ≤ q) (hq' : q ≤ 49.48)
    (hr : -0.372 * (m / 0.243) ≤ r) :
    2 / 143 * (7 * d ^ 2 / 6 + 7 * m ^ 2 * q ^ 2) +
      (24 / 143 - 16 / 121) * (d ^ 2 / 36 + d * q / 3 * r) +
      (8 / 143) * q ^ 2 * (7 / 2) * m ^ 2 ≤ 30 + 720 * m ^ 2 + 25 * r + 4.1 * m := by
  have hd₀ : 0 ≤ d := by linarith only [hd]
  have hq₀ : 0 ≤ q := by linarith only [hq]
  have hl : 1888 ≤ d * q := by
    linarith only [mul_le_mul hd hq (by norm_num : (0 : ℝ) ≤ 49.47) hd₀]
  have hu : d * q ≤ 2050 := by
    linarith only [mul_le_mul hd' hq' hq₀ (by norm_num : (0 : ℝ) ≤ 41.34)]
  have ht : 0 ≤ 0.372 * (m / 0.243) := by positivity
  have he : 0 ≤ r + 0.372 * (m / 0.243) := by linarith only [hr]
  have hc : d * q * r ≤ 2050 * r + 162 * (0.372 * (m / 0.243)) := by
    linarith only [mul_le_mul_of_nonneg_right hu he, mul_le_mul_of_nonneg_right hl ht]
  have hq₂ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq₀ hq' 2) (sq_nonneg m)
  have hdiv : m / 0.243 = m * 1000 / 243 := by
    rw [show (0.243 : ℝ) = 243 / 1000 by norm_num, div_div_eq_mul_div]
  rw [hdiv] at hc hr
  linarith only [pow_le_pow_left₀ hd₀ hd' 2, hq₂, hc, hr, hm, sq_nonneg m]

/-- Uniform chord between the two off-diagonal endpoint bounds in (RE10). -/
theorem self_even_ten_off {m ℓ d q r : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (_hl₀ : 0 ≤ ℓ) (hl : ℓ ≤ 0.10) (hd : 38.18 ≤ d) (hd' : d ≤ 41.34)
    (hq : 49.47 ≤ q) (hq' : q ≤ 49.48) (hr : -0.372 * (m / 0.243) ≤ r) :
    let k : ℝ := 2 / 143
    let h' : ℝ := 24 / 143 - 16 / 121
    let K := 27.636 + 20.5 * m
    23.4 * (1 - m / 0.243) + 17.10 * (m / 0.243) ≤
      9.8563 + 14.295 * ((7 - ℓ) / 6 + r) + 276 / (77 * 6) + 72 / 11 * r -
        (k * (7 * d ^ 2 / 6 + 7 * m ^ 2 * q ^ 2) + h' * (d ^ 2 / 36 + d * q / 3 * r) +
          (8 / 143) * q ^ 2 * (7 / 2) * m ^ 2) / K := by
  intro k h' K
  have hK : 0 < K := by unfold K; positivity
  have hlin : 0 ≤ (14.295 + 72 / 11) * K - 25 := by
    unfold K
    linarith only [hm]
  have he : 0 ≤ r + 0.372 * (m / 0.243) := by linarith only [hr]
  have h₁ := mul_nonneg he hlin
  have h₂ := mul_nonneg (sub_nonneg.mpr hl) hK.le
  rw [le_sub_comm, div_le_iff₀ hK]
  refine (even_ten_off_numerator hm hd hd' hq hq' hr).trans ?_
  unfold K at h₁ h₂ ⊢
  have hdiv : m / 0.243 = m * 1000 / 243 := by
    rw [show (0.243 : ℝ) = 243 / 1000 by norm_num, div_div_eq_mul_div]
  rw [hdiv] at h₁ ⊢
  linarith only [h₁, h₂, mul_nonneg hm (sub_nonneg.mpr hm'), hm, hm']

end HarmonicMap
