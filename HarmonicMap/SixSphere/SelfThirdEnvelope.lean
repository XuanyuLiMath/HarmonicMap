module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The third comparison at fixed even mass proportion

III.1.9, `main.tex` lines 6598–6635. Interpolate the two heights at
spread 0.47. After substituting the chord, clearing a single positive
denominator gives a quadratic check of the spread increment 0.324.
-/

public section

namespace HarmonicMap

local notation "thirdP" => (fun d : ℝ => 101.5 * (0.098 * d + 0.036))
local notation "thirdD" => (fun H d : ℝ => 12 * H + 2.73 - 0.472 * d)
local notation "thirdW" => (fun H d : ℝ => 10 * H - 5.588 + thirdP d / thirdD H d)
local notation "thirdB" => (fun H d : ℝ => (max (thirdW H d) 0 + 0.64 * d) / 8)

private theorem third_height_chord {y : ℝ} (hy : 0.60 ≤ y) (hy' : y ≤ 0.94) :
    0.3818 + 0.00558 * y + 0.02509 * max (y / 1.8 - 1) 0 +
        0.06667 / (1 - 0.241 * y) * min (y / (1 - 8 * y / 27)) 3.858 + 0.03357 * 0.47 ≤
      0.459 + 0.057 * ((y - 0.60) / 0.34) := by
  have hc : 0 < 1 - 0.241 * y := by linarith only [hy']
  have hb : 0 < 1 - 8 * y / 27 := by linarith only [hy']
  have hm : y / 1.8 - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one (by norm_num : (0 : ℝ) < 1.8)]
    linarith only [hy']
  have hp := mul_le_mul_of_nonneg_left (min_le_left (y / (1 - 8 * y / 27)) 3.858)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 0.06667) hc.le)
  have h : 0.06667 / (1 - 0.241 * y) * (y / (1 - 8 * y / 27)) ≤
      0.459 + 0.057 * ((y - 0.60) / 0.34) - (0.3818 + 0.00558 * y + 0.03357 * 0.47) := by
    rw [div_mul_div_comm, div_le_iff₀ (mul_pos hc hb)]
    field_simp
    linarith only [hy, hy', mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy'),
      mul_nonneg (sub_nonneg.mpr hy) (sq_nonneg (0.94 - y))]
  rw [max_eq_right hm]
  linarith only [hp, h]

private theorem third_budget_le {H K d b : ℝ} (hH : 0.3818 + 0.03356 * d ≤ H)
    (hd : d ≤ 0.75) (hHK : H ≤ K) (hb : 0 ≤ 8 * b - 0.64 * d)
    (h : thirdP d ≤ (8 * b - 0.64 * d - (10 * K - 5.588)) * thirdD K d) :
    thirdB H d ≤ b := by
  have hx : 7.21 ≤ thirdD H d := by linarith only [hH, hd]
  have hy : 7.21 ≤ thirdD K d := by linarith only [hH, hd, hHK]
  have hx0 : 0 < thirdD H d := by linarith only [hx]
  have hy0 : 0 < thirdD K d := by linarith only [hy]
  have hp : 12 * thirdP d ≤ 10 * thirdD H d * thirdD K d := by
    linarith only [hd, mul_le_mul hx hy (by norm_num) hx0.le]
  have hr : thirdP d / thirdD H d - thirdP d / thirdD K d ≤ 10 * (K - H) := by
    rw [div_sub_div _ _ hx0.ne' hy0.ne', div_le_iff₀ (mul_pos hx0 hy0)]
    linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hHK)]
  have hw : thirdW H d ≤ 8 * b - 0.64 * d := by
    linarith only [hr, (div_le_iff₀ hy0).mpr h]
  linarith only [max_le hw hb]

private theorem third_budget {H d t : ℝ} (hH : 0.3818 + 0.03356 * d ≤ H)
    (hd : 0.47 ≤ d) (hd' : d ≤ 0.75) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hK : H ≤ 0.459 + 0.057 * t + 0.03357 * (d - 0.47)) :
    thirdB H d ≤ 0.18 ∧ thirdB H d ≤ 0.044 + 0.062 * t + 0.324 * (d - 0.47) := by
  constructor
  · apply third_budget_le hH hd' (K := 0.526) (by linarith only [hK, hd', ht'])
      (by linarith only [hd'])
    linarith only [hd', sq_nonneg (d - 0.75)]
  · apply third_budget_le hH hd' hK (by linarith only [ht, hd])
    linarith only [ht, hd, mul_nonneg ht (sub_nonneg.mpr ht'),
      mul_nonneg ht (sub_nonneg.mpr hd), mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hd')]

/-- The uniform and interpolated bounds for the maximum defining T₃,
proved simultaneously at every admissible proportion `v`. -/
theorem self_third_envelope {z d v H : ℝ} (hz : 0 < z) (hz' : z ≤ 0.94)
    (hd : 0.47 ≤ d) (hd' : d ≤ 0.75) (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hH : 0.3818 + 0.03356 * d ≤ H) :
    let u := max 0.60 z
    let H₀ := 0.3818 + 0.00558 * u + 0.02509 * max (u / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * u) * min (u / (1 - 8 * u / 27)) 3.858
    let B := thirdB H d
    let T := 0.132 * z * v * (1 - v) + v * B
    H ≤ H₀ + 0.03357 * d →
      T ≤ 0.18 ∧ T ≤ 0.049 + (u - 0.60) / 0.34 * (0.107 - 0.049) + 0.324 * (d - 0.47) := by
  intro u H₀ B T hu
  have hu0 : 0.60 ≤ u := le_max_left _ _
  have hu' : u ≤ 0.94 := max_le (by norm_num) hz'
  have hzu : z ≤ u := le_max_right _ _
  let t := (u - 0.60) / 0.34
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu0) (by norm_num)
  have ht' : t ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 0.34)).mpr
    (by linarith only [hu'])
  have hC : H₀ + 0.03357 * 0.47 ≤ 0.459 + 0.057 * t := third_height_chord hu0 hu'
  have hK : H ≤ 0.459 + 0.057 * t + 0.03357 * (d - 0.47) := by linarith only [hu, hC]
  obtain ⟨hb, hb'⟩ := third_budget hH hd hd' ht ht' hK
  have hv0 := sub_nonneg.mpr hv'
  have hvv := mul_nonneg hv hv0
  unfold T B
  constructor
  · have hp : 0.132 * z * v * (1 - v) ≤ 0.132 * z * (1 - v) :=
      mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (mul_nonneg (by norm_num) hz.le) hv') hv0
    linarith only [hp, mul_le_mul_of_nonneg_left hb hv, mul_le_mul_of_nonneg_right hz' hv0, hv0]
  have h₁ : 0.132 * 0.60 * v * (1 - v) + v * 0.044 ≤ 0.049 := by
    linarith only [sq_nonneg (0.1584 * v - 0.1232)]
  have h₂ : 0.132 * 0.94 * v * (1 - v) + v * 0.106 ≤ 0.107 := by
    linarith only [sq_nonneg (0.24816 * v - 0.23008)]
  have hy : u = 0.60 + 0.34 * t := by unfold t; ring
  change _ ≤ 0.049 + t * (0.107 - 0.049) + 0.324 * (d - 0.47)
  linarith only [mul_le_mul_of_nonneg_left hb' hv, mul_le_mul_of_nonneg_right hzu hvv,
    congrArg (· * (v * (1 - v))) hy, mul_nonneg hv0 (sub_nonneg.mpr hd),
    mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left h₂ ht]

end HarmonicMap
