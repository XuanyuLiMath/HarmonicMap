module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The spread reduction at height at most 0.665

III.1.9, `main.tex` lines 6789–6813. Interpolate the positive part
between spreads 0.36 and 0.47, then bound the reciprocal terms at
spread 0.36 by completing a square.
-/

public section

namespace HarmonicMap

local notation "sixthP" => (fun d : ℝ => 101.5 * (0.098 * d + 0.036))
local notation "sixthD" => (fun H d : ℝ => 12 * H + 3.50 - 0.95 * d)

private theorem sixth_chord {d H : ℝ} (hd : 0.36 ≤ d) (hd' : d ≤ 0.47)
    (hH : 0.3818 + 0.03356 * d ≤ H) (hH' : H ≤ 0.452 + 0.03357 * d) :
    max (10 * H - 5.65 + sixthP d / sixthD H d + 0.471 * d) 0 ≤ 24 / 11 * (d - 0.36) := by
  let K := 0.452 + 0.03357 * d
  have hK : H ≤ K := hH'
  have hx : 7.82 ≤ sixthD H d := by linarith only [hH, hd']
  have hy : 7.82 ≤ sixthD K d := by linarith only [hx, hK]
  have hx0 : 0 < sixthD H d := by linarith only [hx]
  have hy0 : 0 < sixthD K d := by linarith only [hy]
  have hp : 12 * sixthP d ≤ 10 * sixthD H d * sixthD K d := by
    linarith only [hd', mul_le_mul hx hy (by norm_num) hx0.le]
  have hr : sixthP d / sixthD H d - sixthP d / sixthD K d ≤ 10 * (K - H) := by
    rw [div_sub_div _ _ hx0.ne' hy0.ne', div_le_iff₀ (mul_pos hx0 hy0)]
    linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hK)]
  have hc : sixthP d / sixthD K d ≤ 24 / 11 * (d - 0.36) - (10 * K - 5.65 + 0.471 * d) := by
    rw [div_le_iff₀ hy0]
    unfold K
    linarith only [hd, hd', mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hd')]
  exact max_le (by linarith only [hr, hc]) (by linarith only [hd])

/-- The sixth cost is small enough to absorb its excess term and is strictly
below the lower comparison at every spread in the interval. -/
theorem self_sixth_budget {z d H : ℝ} (hz : 0 < z) (hz' : z ≤ 0.665)
    (hd : 0.36 ≤ d) (hd' : d ≤ 0.47) (hH : 0.3818 + 0.03356 * d ≤ H)
    (hH' : H ≤ 0.452 + 0.03357 * d) :
    let T := 0.0075 + max (10 * H - 5.65 +
      101.5 * (0.098 * d + 0.036) / (12 * H + 3.50 - 0.95 * d) + 0.471 * d) 0 / 8
    T ≤ 0.0375 ∧ T < 1.2 / (1 - 0.2407 * z) - 1.600 - 0.0056 * z +
      ((0.2399 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.0336) * d := by
  intro T
  have hT : T ≤ 0.0075 + 3 / 11 * (d - 0.36) := by
    unfold T
    linarith only [sixth_chord hd hd' hH hH']
  refine ⟨by linarith only [hT, hd'], ?_⟩
  have hA : 0.4375 ≤ 21 * d / (9 + 23 * d) := by
    rw [le_div_iff₀ (by linarith only [hd] : 0 < 9 + 23 * d)]
    linarith only [hd]
  have hd0 : 0 ≤ d := by linarith only [hd]
  have hp : 0.134874 + 0.50 * (d - 0.36) * z ≤
      (0.2399 + 0.308 * (21 * d / (9 + 23 * d))) * d := by
    linarith only [hd, mul_le_mul_of_nonneg_right hA hd0,
      mul_le_mul_of_nonneg_left hz' (sub_nonneg.mpr hd)]
  have hq := div_le_div_of_nonneg_right hp hz.le
  rw [add_div, mul_div_cancel_right₀ _ hz.ne'] at hq
  have h0 : 0 < 1 - 0.2407 * z := by linarith only [hz']
  have hc : 1.627 < 1.2 / (1 - 0.2407 * z) + 0.134874 / z := by
    rw [div_add_div _ _ h0.ne' hz.ne', lt_div_iff₀ (mul_pos h0 hz)]
    linarith only [sq_nonneg
      (2 * 1.627 * 0.2407 * z - (1.627 + 0.134874 * 0.2407 - 1.2))]
  rw [sub_mul, div_mul_eq_mul_div]
  linarith only [hT, hq, hc, hd, hz']

end HarmonicMap
