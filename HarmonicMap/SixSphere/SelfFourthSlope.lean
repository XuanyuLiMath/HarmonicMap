module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# III.1.9. Mean exclusion on the shorter interval

At `e = 0.023` the radius factor is `1.138`. Bound both increments from
`z = 0.58`, `e = 0.023` by algebra, retaining the square root of the spread
in the endpoint estimate. The argument includes zero spread.
-/

open scoped Real

public section

namespace HarmonicMap

private theorem fourth_root {d e : ℝ} (hd : 0 ≤ d) (hd' : d ≤ 0.47) (he : 0.023 ≤ e) :
    √(d * (1 + 6 * e) * e) ≤ 0.162 * √d + 3 * (e - 0.023) := by
  have h : 1.276 * d ≤ 0.972 * √d := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, mul_pow, Real.sq_sqrt hd]
    linarith only [hd, mul_le_mul_of_nonneg_right hd' hd]
  have he0 := sub_nonneg.mpr he
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  linarith only [Real.sq_sqrt hd, hd, mul_le_mul_of_nonneg_right h he0,
    mul_le_mul_of_nonneg_right hd' (sq_nonneg (e - 0.023)), sq_nonneg (e - 0.023)]

private theorem fourth_cost {z d e : ℝ} (hz : 0.58 ≤ z) (hz' : z ≤ 0.94)
    (hd : 0 ≤ d) (hd' : d ≤ 0.47) (he : 0.023 ≤ e) (he' : e ≤ 0.065) :
    let R := 1 + 6 * e
    R * ((0.087 + 0.132 * z * R) / 4 + 0.15 * max (z - 0.60) 0) + 1.26 * √(d * R * e) ≤
      1.138 * ((0.087 + 0.132 * 0.58 * 1.138) / 4) + 0.215 * (z - 0.58)
        + 0.205 * √d + 5 * (e - 0.023) := by
  have hR : 0 ≤ 1 + 6 * e := by linarith only [he]
  have hm : max (z - 0.60) 0 ≤ z - 0.58 := max_le (by linarith) (by linarith)
  have h : z * (1 + 6 * e + 1.138) ≤ 0.94 * (1.39 + 1.138) :=
    mul_le_mul hz' (by linarith only [he']) (by linarith only [hR]) (by norm_num)
  have hs : 6 * (0.087 / 4 + 0.132 / 4 * (z * (1 + 6 * e + 1.138)) +
      0.15 * (z - 0.58)) + 1.26 * 3 ≤ 5 := by linarith only [h, hz']
  dsimp only
  linarith only [hz, Real.sqrt_nonneg d, fourth_root hd hd' he,
    mul_le_mul_of_nonneg_left hm hR, mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr he)]

private theorem fourth_gain {z d : ℝ} (hz : 0.58 ≤ z) (hd : 0 ≤ d) (hd' : d ≤ 0.47) :
    (0.051 + 0.308 * (1.05 * d)) * 50 / 29 * d - 0.29 * (z - 0.58) ≤
      (0.051 + 0.308 * (21 * d / (9 + 23 * d))) / z * d := by
  have ha : 1.05 * d ≤ 21 * d / (9 + 23 * d) := by
    rw [le_div_iff₀ (by linarith only [hd])]
    linarith only [mul_le_mul_of_nonneg_right hd' hd, hd]
  have hb : (0.051 + 0.308 * (1.05 * d)) * d ≤ 0.29 * 0.58 ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_right hd' hd, hd']
  rw [div_mul_eq_mul_div _ z, le_div_iff₀ (by linarith only [hz])]
  linarith only [mul_le_mul_of_nonneg_right ha hd,
    mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr hz), sq_nonneg (z - 0.58)]

/-- At and above the mean threshold, the row II inequality is strictly reversed. -/
theorem self_fourth_mean {z d e : ℝ} (hz : 0.58 ≤ z) (hz' : z ≤ 0.94)
    (hd : 0 ≤ d) (hd' : d ≤ 0.47) (he : 0.023 ≤ e) (he' : e ≤ 0.065) :
    let R := 1 + 6 * e
    let B := 1.68 / (1 - 0.2407 * z) - 2.0422 - 0.00782 * z
      + ((0.051 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.03978) * d
    let M := 8.81 - 1.13 * d + 1.036 * z + 2.17 * z ^ 2
    R * ((0.087 + 0.132 * z * R) / 4 + 0.15 * max (z - 0.60) 0) + 1.26 * √(d * R * e) <
      B + M * e := by
  have hg : 1.952 + 0.54 * (z - 0.58) ≤ 1.68 / (1 - 0.2407 * z) := by
    rw [le_div_iff₀ (by linarith only [hz'])]
    linarith only [hz, sq_nonneg (z - 0.58)]
  have hm : 9.60 ≤ 8.81 - 1.13 * d + 1.036 * z + 2.17 * z ^ 2 := by
    linarith only [hd', hz, sq_nonneg (z - 0.58)]
  have hq : 0.205 * √d < 0.088 + 0.557 * d ^ 2 := by
    linarith only [sq_nonneg (√d - 0.5), Real.sq_sqrt hd, sq_nonneg (d - 0.2), hd]
  dsimp only
  apply lt_of_le_of_lt (fourth_cost hz hz' hd hd' he he')
  linarith only [hg, fourth_gain hz hd hd', hq, hd, hz, he, sq_nonneg (z - 0.58),
    sq_nonneg d, mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr he)]

end HarmonicMap
