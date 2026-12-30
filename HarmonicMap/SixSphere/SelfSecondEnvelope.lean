module

public import HarmonicMap.SixSphere.SelfSecondBudget
public import HarmonicMap.SixSphere.SelfSecondHeight
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# High-z interpolation for the second comparison

III.1.8, `main.tex` lines 6447–6473. Interpolate each fixed proportion
of the even mass. Taking the independent endpoint bounds afterwards
suffices to control the maximum without needing a maximizer.
-/

public section

namespace HarmonicMap

local notation "bCost" => (fun H d : ℝ => (max (10 * H - 7.73 +
  166 * (0.098 * d + 0.036) / (12 * H + 4.15 - 0.48 * d)) 0 + 1.02 * d) / 8)
local notation "vCost" => (fun v z H d : ℝ =>
  (0.131 + 0.144 * z) * v * (1 - v) + v * bCost H d)
local notation "tCost" => (fun d L R : ℝ => (1 - d / 0.75) * L + d / 0.75 * R)

private theorem second_max {v a b T : ℝ} (hv : v ≤ 1) (ha : 0 < a)
    (h : (b ≤ a ∧ (a + b) ^ 2 ≤ 4 * a * T) ∨ (a ≤ b ∧ b ≤ T)) :
    a * v * (1 - v) + v * b ≤ T := by
  rcases h with ⟨-, h⟩ | ⟨h, h'⟩
  · apply le_of_mul_le_mul_left _ ha
    linarith only [sq_nonneg (a + b - 2 * a * v), h]
  · linarith only [h', mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hv),
      mul_nonneg ha.le (sq_nonneg (1 - v))]

private theorem second_spread_node {v d z H L R : ℝ} (hv : 0 ≤ v)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) (hH : 0.53452 ≤ H)
    (hl : vCost v z H 0 ≤ L) (hr : vCost v z (H + 0.03978 * 0.75) 0.75 ≤ R) :
    vCost v z (H + 0.03978 * d) d ≤ tCost d L R := by
  have h : d / 0.75 ≤ 1 := (div_le_iff₀ (by norm_num)).mpr (by linarith)
  have h₁ := mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h)
  have h₂ := mul_le_mul_of_nonneg_left hr (div_nonneg hd (by norm_num : (0 : ℝ) ≤ 0.75))
  have h₃ := mul_le_mul_of_nonneg_left (self_second_budget_spread hH hd hd') hv
  linear_combination h₁ + h₂ + h₃

private theorem second_node_0 {v d : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) :
    vCost v 0.94 (0.700 + 0.03978 * d) d ≤ tCost d 0.067 0.227 := by
  apply second_spread_node hv hd hd' (by norm_num)
  · apply second_max hv' (by norm_num)
    norm_num [max_def]
  · apply second_max hv' (by norm_num)
    norm_num [max_def]

private theorem second_node_1 {v d : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) :
    vCost v 1.20 (0.790 + 0.03978 * d) d ≤ tCost d 0.121 0.323 := by
  apply second_spread_node hv hd hd' (by norm_num)
  · apply second_max hv' (by norm_num)
    norm_num [max_def]
  · apply second_max hv' (by norm_num)
    norm_num [max_def]

private theorem second_node_2 {v d : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) :
    vCost v 1.50 (0.943 + 0.03978 * d) d ≤ tCost d 0.269 0.494 := by
  apply second_spread_node hv hd hd' (by norm_num)
  · apply second_max hv' (by norm_num)
    norm_num [max_def]
  · apply second_max hv' (by norm_num)
    norm_num [max_def]

private theorem second_node_3 {v d : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) :
    vCost v 1.80 (1.186 + 0.03978 * d) d ≤ tCost d 0.558 0.775 := by
  apply second_spread_node hv hd hd' (by norm_num)
  · apply second_max hv' (by norm_num)
    norm_num [max_def]
  · apply second_max hv' (by norm_num)
    norm_num [max_def]

private theorem second_node_4 {v d : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) :
    vCost v 2.323 (1.383 + 0.03978 * d) d ≤ tCost d 0.800 1.007 := by
  apply second_spread_node hv hd hd' (by norm_num)
  · apply second_max hv' (by norm_num)
    norm_num [max_def]
  · apply second_max hv' (by norm_num)
    norm_num [max_def]

private theorem second_z_chord {v d z H l r h k p q a b : ℝ}
    (hv : 0 ≤ v) (hd : 0 ≤ d) (hd' : d ≤ 0.75)
    (hH : 0.53452 ≤ H) (hh : 0.53452 ≤ h) (hk : 0.53452 ≤ k)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (hz : z = a * l + b * r)
    (hu : H ≤ a * h + b * k + 0.03978 * d)
    (hl : vCost v l (h + 0.03978 * d) d ≤ p)
    (hr : vCost v r (k + 0.03978 * d) d ≤ q) :
    vCost v z H d ≤ a * p + b * q := by
  have hx : H ≤ a * (h + 0.03978 * d) + b * (k + 0.03978 * d) := by
    linarith only [hu, congrArg (· * d) hab]
  have hm := self_second_budget_mono hH hd hd' hx
  have hc := self_second_budget_chord
    (show 0.53452 ≤ h + 0.03978 * d by linarith only [hh, hd])
    (show 0.53452 ≤ k + 0.03978 * d by linarith only [hk, hd]) hd hd' ha hb hab
  have h₁ := mul_le_mul_of_nonneg_left hl ha
  have h₂ := mul_le_mul_of_nonneg_left hr hb
  have h₃ := mul_le_mul_of_nonneg_left (hm.trans hc) hv
  rw [hz]
  linear_combination h₁ + h₂ + h₃ - 0.131 * v * (1 - v) * hab

/-- The four bounds T₂* at fixed v, with linear interpolation in both d and z. -/
theorem self_second_envelope {v z d H : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hz : 0.94 ≤ z) (hz' : z ≤ 2.323) (hd : 0 ≤ d) (hd' : d ≤ 0.75)
    (hH : 0.53452 ≤ H)
    (hu : H ≤ 1.4 * (0.3818 + 0.00558 * z + 0.02509 * max (z / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * z) * min (z / (1 - 8 * z / 27)) 3.858) + 0.03978 * d) :
    let C := vCost v z H d
    let T0 := tCost d 0.067 0.227
    let T1 := tCost d 0.121 0.323
    let T2 := tCost d 0.269 0.494
    let T3 := tCost d 0.558 0.775
    let T4 := tCost d 0.800 1.007
    (z ≤ 1.20 → C ≤ (1.20 - z) / 0.26 * T0 + (z - 0.94) / 0.26 * T1) ∧
    (1.20 ≤ z → z ≤ 1.50 → C ≤ (1.50 - z) / 0.30 * T1 + (z - 1.20) / 0.30 * T2) ∧
    (1.50 ≤ z → z ≤ 1.80 → C ≤ (1.80 - z) / 0.30 * T2 + (z - 1.50) / 0.30 * T3) ∧
    (1.80 ≤ z → C ≤ (2.323 - z) / 0.523 * T3 + (z - 1.80) / 0.523 * T4) := by
  intro C T0 T1 T2 T3 T4
  obtain ⟨h₁, h₂, h₃, h₄⟩ := self_second_height_chord hz hz'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    exact second_z_chord hv hd hd' hH (by norm_num) (by norm_num)
      (div_nonneg (sub_nonneg.mpr h) (by norm_num))
      (div_nonneg (sub_nonneg.mpr hz) (by norm_num)) (by ring) (by ring)
      (hu.trans (add_le_add_left (h₁ h) _))
      (second_node_0 hv hv' hd hd') (second_node_1 hv hv' hd hd')
  · intro h h'
    exact second_z_chord hv hd hd' hH (by norm_num) (by norm_num)
      (div_nonneg (sub_nonneg.mpr h') (by norm_num))
      (div_nonneg (sub_nonneg.mpr h) (by norm_num)) (by ring) (by ring)
      (hu.trans (add_le_add_left (h₂ h h') _))
      (second_node_1 hv hv' hd hd') (second_node_2 hv hv' hd hd')
  · intro h h'
    exact second_z_chord hv hd hd' hH (by norm_num) (by norm_num)
      (div_nonneg (sub_nonneg.mpr h') (by norm_num))
      (div_nonneg (sub_nonneg.mpr h) (by norm_num)) (by ring) (by ring)
      (hu.trans (add_le_add_left (h₃ h h') _))
      (second_node_2 hv hv' hd hd') (second_node_3 hv hv' hd hd')
  · intro h
    exact second_z_chord hv hd hd' hH (by norm_num) (by norm_num)
      (div_nonneg (sub_nonneg.mpr hz') (by norm_num))
      (div_nonneg (sub_nonneg.mpr h) (by norm_num)) (by ring) (by ring)
      (hu.trans (add_le_add_left (h₄ h) _))
      (second_node_3 hv hv' hd hd') (second_node_4 hv hv' hd hd')

end HarmonicMap
