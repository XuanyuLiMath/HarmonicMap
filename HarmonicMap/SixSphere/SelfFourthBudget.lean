module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Short range budgets at spreads at most 0.47

III.1.9, `main.tex` lines 6654–6661 and 6700–6745. The height is
bounded by an affine function of the interpolation parameter. After
clearing the positive denominator, the budget follows from the two
endpoint checks and a nonnegative quadratic remainder.
-/

public section

namespace HarmonicMap

local notation "baseH" => (fun y : ℝ =>
  0.3818 + 0.00558 * y + 0.02509 * max (y / 1.8 - 1) 0 +
    0.06667 / (1 - 0.241 * y) * min (y / (1 - 8 * y / 27)) 3.858)

private theorem height_frac {y r : ℝ} (hy' : y ≤ 0.94)
    (h : 0.06667 * y ≤ (r - (0.3818 + 0.00558 * y)) * ((1 - 0.241 * y) * (1 - 8 * y / 27))) :
    baseH y ≤ r := by
  have hc : 0 < 1 - 0.241 * y := by linarith only [hy']
  have hb : 0 < 1 - 8 * y / 27 := by linarith only [hy']
  have hm : y / 1.8 - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one (by norm_num : (0 : ℝ) < 1.8)]
    linarith only [hy']
  have hp := mul_le_mul_of_nonneg_left (min_le_left (y / (1 - 8 * y / 27)) 3.858)
    (div_nonneg (by norm_num : (0 : ℝ) ≤ 0.06667) hc.le)
  have hh := (div_le_iff₀ (mul_pos hc hb)).mpr h
  rw [← div_mul_div_comm] at hh
  dsimp only
  rw [max_eq_right hm]
  linarith only [hp, hh]

private theorem short_budget {H K P a b : ℝ} (hh : H ≤ K) (hp : P ≤ 16)
    (hx : 10 ≤ 12 * H + b) (h : P ≤ (a - 10 * K) * (12 * K + b)) :
    10 * H + P / (12 * H + b) ≤ a := by
  have hy : 10 ≤ 12 * K + b := by linarith only [hx, hh]
  have hx0 : 0 < 12 * H + b := by linarith only [hx]
  have hy0 : 0 < 12 * K + b := by linarith only [hy]
  have hp' : 12 * P ≤ 10 * (12 * H + b) * (12 * K + b) := by
    linarith only [hp, mul_le_mul hx hy (by norm_num) hx0.le]
  have hr : P / (12 * H + b) - P / (12 * K + b) ≤ 10 * (K - H) := by
    rw [div_sub_div _ _ hx0.ne' hy0.ne', div_le_iff₀ (mul_pos hx0 hy0)]
    linarith only [mul_le_mul_of_nonneg_right hp' (sub_nonneg.mpr hh)]
  linarith only [hr, (div_le_iff₀ hy0).mpr h]

/-- Positive part of the degree-two cost in row II at small spread. -/
theorem self_fourth_budget {z d H : ℝ} (hz : 0 < z) (hz' : z ≤ 0.94)
    (hd : 0 ≤ d) (hd' : d ≤ 0.47) (hH : 0.53452 ≤ H) :
    let u := max 0.60 z
    let H₀ := baseH u
    H ≤ 1.4 * H₀ + 0.03978 * d →
      max (10 * H - 7.81 + 166 * (0.098 * d + 0.036) / (12 * H + 5 - 0.56 * d)) 0 / 8 ≤
        0.15 * max (z - 0.60) 0 := by
  intro u H₀ hU
  have hzI : z ∈ Set.Ioc (0 : ℝ) 0.94 := ⟨hz, hz'⟩
  have hdI : d ∈ Set.Icc (0 : ℝ) 0.47 := ⟨hd, hd'⟩
  have hu : 0.60 ≤ u := le_max_left _ _
  have hu' : u ≤ 0.94 := max_le (by norm_num) hzI.2
  let t := (u - 0.60) / 0.34
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hu) (by norm_num)
  have ht' : t ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 0.34)).mpr
    (by linarith only [hu'])
  have hc : H₀ ≤ (0.638 + 0.081 * t - 0.03978 * 0.47) / 1.4 := by
    apply height_frac hu'
    unfold t
    field_simp
    linarith only [hu, hu', mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hu'),
      mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg (0.94 - u))]
  have hK : H ≤ 0.638 + 0.081 * t := by
    linarith only [hU, (le_div_iff₀ (by norm_num : (0 : ℝ) < 1.4)).mp hc, hd']
  have hb : 10 * H + 166 * (0.098 * d + 0.036) / (12 * H + (5 - 0.56 * d)) ≤
      7.81 + 0.408 * t := by
    apply short_budget hK (by linarith only [hdI.2]) (by linarith only [hH, hd'])
    linarith only [ht, ht', hd', mul_nonneg ht (sub_nonneg.mpr ht'),
      mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hd')]
  rw [← add_sub_assoc] at hb
  have hm : max (10 * H - 7.81 + 166 * (0.098 * d + 0.036) / (12 * H + 5 - 0.56 * d)) 0 ≤
      0.408 * t := max_le (by linarith only [hb]) (by linarith only [ht])
  have hy : 0.34 * t = u - 0.60 := by unfold t; ring
  have hr : u - 0.60 ≤ max (z - 0.60) 0 := by
    rw [sub_le_iff_le_add]
    apply max_le
    · linarith only [le_max_right (z - 0.60) 0]
    · linarith only [le_max_left (z - 0.60) 0]
  linarith only [hm, hy, hr]

/-- Bounds on the expression maximized to define T₄ at each proportion `v`. -/
theorem self_fifth_budget {z d v H : ℝ} (hz : 0.665 ≤ z) (hz' : z ≤ 0.94)
    (hd : 0 ≤ d) (hd' : d ≤ 0.47) (hv : 0 ≤ v) (hv' : v ≤ 1) (hH : 0.5981 ≤ H) :
    let u := max 0.60 z
    let H₀ := baseH u
    let T := (0.024 + 0.093 * z) * v * (1 - v) +
      v / 8 * (0.50 * d + max (10 * H - 8.62 +
        193 * (0.098 * d + 0.036) / (12 * H + 5.6 - 0.590 * d)) 0)
    H ≤ 47 / 30 * H₀ + 0.04199 * d →
      T ≤ 0.10 ∧ T ≤ 0.022 + 0.038 * d + 0.29 * (z - 0.665) := by
  intro u H₀ T hU
  let t := (z - 0.665) / 0.275
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz) (by norm_num)
  have ht' : t ≤ 1 := (div_le_one (by norm_num : (0 : ℝ) < 0.275)).mpr
    (by linarith only [hz'])
  have hc : H₀ ≤ (0.728 + 0.076 * t - 0.04199 * 0.47) / (47 / 30) := by
    have hu : u = z := max_eq_right (by linarith only [hz])
    unfold H₀
    rw [hu]
    apply height_frac hz'
    unfold t
    field_simp
    linarith only [hz, hz', mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hz'),
      mul_nonneg (sub_nonneg.mpr hz) (sq_nonneg (0.94 - z))]
  have hK : H ≤ 0.728 + 0.076 * t := by
    linarith only [hU, (le_div_iff₀ (by norm_num : (0 : ℝ) < 47 / 30)).mp hc, hd']
  have hb : 10 * H + 193 * (0.098 * d + 0.036) / (12 * H + (5.6 - 0.590 * d)) ≤
      8.62 + 0.485 * t := by
    apply short_budget hK (by linarith only [hd']) (by linarith only [hH, hd'])
    linarith only [ht, ht', hd, hd', mul_nonneg ht (sub_nonneg.mpr ht'),
      mul_nonneg (sub_nonneg.mpr ht') (sub_nonneg.mpr hd')]
  rw [← add_sub_assoc] at hb
  have hm : max (10 * H - 8.62 + 193 * (0.098 * d + 0.036) / (12 * H + 5.6 - 0.590 * d)) 0 ≤
      0.485 * t := max_le (by linarith only [hb]) (by linarith only [ht])
  have h₁ : (0.024 + 0.093 * 0.665) * v * (1 - v) + v / 8 * (0.50 * d) ≤
      0.022 + 0.038 * d := by
    linarith only [sq_nonneg (2 * 0.085845 * v - (0.085845 + 0.0625 * d)), hd, hd',
      mul_nonneg hd (sub_nonneg.mpr hd')]
  have h₂ : (0.024 + 0.093 * 0.94) * v * (1 - v) + v / 8 * (0.50 * d + 0.485) ≤ 0.10 := by
    linarith only [sq_nonneg (2 * 0.11142 * v - (0.11142 + 0.090)),
      mul_le_mul_of_nonneg_left hd' hv]
  have hzq : z = 0.665 + 0.275 * t := by unfold t; ring
  have hT : T ≤ (1 - t) * (0.022 + 0.038 * d) + t * 0.10 := by
    unfold T
    linarith only [mul_le_mul_of_nonneg_left hm hv,
      mul_le_mul_of_nonneg_right hzq.le (mul_nonneg hv (sub_nonneg.mpr hv')),
      mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left h₂ ht]
  constructor
  · linarith only [hT, ht', mul_le_mul_of_nonneg_left hd' (sub_nonneg.mpr ht')]
  · linarith only [hT, hzq, ht, mul_nonneg ht hd]

end HarmonicMap
