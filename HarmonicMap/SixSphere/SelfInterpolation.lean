module

public import HarmonicMap.SixSphere.SelfBudgetChord
public import HarmonicMap.SixSphere.SelfHeightChord
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolation in the first comparison

III.1.8, `main.tex` lines 6338–6364. Evaluate the two envelope columns
directly at the rounded upper heights. Above 1.50 the larger column
suffices for both projection payments.
-/

public section

namespace HarmonicMap

local notation "rowW" => (fun H d : ℝ => 10 * H - 5.53 +
  101.5 * (0.098 * d + 0.036) / (12 * H + 2.04 - 0.242 * d))
local notation "rowB" => (fun H d : ℝ => (max (rowW H d) 0 + 0.845 * d) / 8)
local notation "rowT" => (fun Y B : ℝ =>
  ite (B ≤ Y + 0.394) (Y + (B + 0.394 - Y) ^ 2 / 1.576) B)

private theorem row_node_0 {Y : ℝ} (hY : Y = 0.030 ∨ Y = 0.097) :
    rowT Y (rowB 0.468 0.75) ≤ (if Y = 0.030 then 0.205 else 0.230 : ℝ) := by
  rcases hY with rfl | rfl <;> norm_num [max_def]

private theorem row_node_1 {Y : ℝ} (hY : Y = 0.030 ∨ Y = 0.097) :
    rowT Y (rowB 0.518 0.75) ≤ (if Y = 0.030 then 0.239 else 0.260 : ℝ) := by
  rcases hY with rfl | rfl <;> norm_num [max_def]

private theorem row_node_2 {Y : ℝ} (hY : Y = 0.030 ∨ Y = 0.097) :
    rowT Y (rowB 0.589 0.75) ≤ (if Y = 0.030 then 0.295 else 0.310 : ℝ) := by
  rcases hY with rfl | rfl <;> norm_num [max_def]

private theorem row_node_3 {Y : ℝ} (hY : Y = 0.030 ∨ Y = 0.097) :
    rowT Y (rowB 0.698 0.75) ≤ 0.404 := by
  rcases hY with rfl | rfl <;> norm_num [max_def]

private theorem row_node_4 {Y : ℝ} (hY : Y = 0.030 ∨ Y = 0.097) :
    rowT Y (rowB 0.872 0.75) ≤ 0.592 := by
  rcases hY with rfl | rfl <;> norm_num [max_def]

private theorem row_node_5 {Y : ℝ} (hY : Y = 0.030 ∨ Y = 0.097) :
    rowT Y (rowB 1.013 0.75) ≤ 0.755 := by
  rcases hY with rfl | rfl <;> norm_num [max_def]

private theorem row_chord {Y H d a b h k p q m L : ℝ}
    (hY : Y ≤ 0.097) (hH : 0.3818 ≤ H) (hd : 0.75 ≤ d)
    (hh : 0.3818 ≤ h) (hk : 0.3818 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) (hu : H ≤ a * h + b * k)
    (hp : rowT Y (rowB h 0.75) ≤ p) (hq : rowT Y (rowB k 0.75) ≤ q)
    (hm : m ≤ 12 * H + 2.04 - 0.242 * 0.75) (hm0 : 0 < m)
    (hs : (0.3357 + 0.845 + 9.947 / m) / 8 ≤ L) :
    rowT Y (rowB (H + 0.03357 * (d - 0.75)) d) ≤ a * p + b * q + L * (d - 0.75) := by
  refine (self_budget_increment hY hH hd).trans (add_le_add ?_ ?_)
  · have hb0 : 0 ≤ rowB H 0.75 :=
      div_nonneg (add_nonneg (le_max_right _ _) (by norm_num)) (by norm_num)
    refine (self_row_envelope_mono hY hb0 (self_budget_mono hH (by norm_num) hu)).1.trans ?_
    exact (self_budget_chord hY hh hk ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left hp ha) (mul_le_mul_of_nonneg_left hq hb))
  · apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr hd)
    linarith only [hs, div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 9.947 by norm_num) hm0 hm]

/-- The five chords and their spread increments, before substituting into (24). -/
theorem self_row_chords {Y d z : ℝ} (hY : Y = 0.030 ∨ Y = 0.097)
    (hd : 0.75 ≤ d) (hz' : z ≤ 2.323) :
    let u := max 0.60 z
    let H := 0.3818 + 0.00558 * u + 0.02509 * max (u / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * u) * min (u / (1 - 8 * u / 27)) 3.858 + 0.03357 * d
    let T := rowT Y (rowB H d)
    let y := max 0.60 z
    let t₀ : ℝ := if Y = 0.030 then 0.205 else 0.230
    let t₁ : ℝ := if Y = 0.030 then 0.239 else 0.260
    let t₂ : ℝ := if Y = 0.030 then 0.295 else 0.310
    (y ≤ 0.90 → T ≤ (0.90 - y) / 0.30 * t₀ + (y - 0.60) / 0.30 * t₁
      + 0.336 * (d - 0.75)) ∧
    (0.90 ≤ y → y ≤ 1.20 → T ≤ (1.20 - y) / 0.30 * t₁ + (y - 0.90) / 0.30 * t₂
      + 0.336 * (d - 0.75)) ∧
    (1.20 ≤ y → y ≤ 1.50 → T ≤ (1.50 - y) / 0.30 * t₂ + (y - 1.20) / 0.30 * 0.404
      + 0.288 * (d - 0.75)) ∧
    (1.50 ≤ y → y ≤ 1.80 → T ≤ (1.80 - y) / 0.30 * 0.404 + (y - 1.50) / 0.30 * 0.592
      + 0.270 * (d - 0.75)) ∧
    (1.80 ≤ y → T ≤ (2.323 - y) / 0.523 * 0.592 + (y - 1.80) / 0.523 * 0.755
      + 0.270 * (d - 0.75)) := by
  intro u H T y t₀ t₁ t₂
  have hy : 0.60 ≤ y := le_max_left _ _
  have hy' : y ≤ 2.323 := max_le (by norm_num) hz'
  let K := 0.3818 + 0.00558 * y + 0.02509 * max (y / 1.8 - 1) 0 +
    0.06667 / (1 - 0.241 * y) * min (y / (1 - 8 * y / 27)) 3.858 + 0.03357 * 0.75
  obtain ⟨ha, hb, hc, hf, hg⟩ := self_height_chord hy hy'
  obtain ⟨h6, h8, h10⟩ := self_height_lower hy hy'
  have hK : 0.3818 ≤ K := by
    change 6.62 ≤ 12 * K + 2.04 - 0.242 * 0.75 at h6
    linarith only [h6]
  have hY' : Y ≤ 0.097 := by rcases hY with rfl | rfl <;> norm_num
  have he : H = K + 0.03357 * (d - 0.75) := by dsimp only [H, K, y, u]; ring
  unfold T
  rw [he]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact row_chord hY' hK hd (by norm_num) (by norm_num)
      (div_nonneg (sub_nonneg.mpr h) (by norm_num))
      (div_nonneg (sub_nonneg.mpr hy) (by norm_num)) (by ring) (ha h)
      (row_node_0 hY) (row_node_1 hY) h6 (by norm_num) (by norm_num)
  · intro h h'
    exact row_chord hY' hK hd (by norm_num) (by norm_num)
      (div_nonneg (sub_nonneg.mpr h') (by norm_num))
      (div_nonneg (sub_nonneg.mpr h) (by norm_num)) (by ring) (hb h h')
      (row_node_1 hY) (row_node_2 hY) h6 (by norm_num) (by norm_num)
  · intro h h'
    exact row_chord hY' hK hd (by norm_num) (by norm_num)
      (div_nonneg (sub_nonneg.mpr h') (by norm_num))
      (div_nonneg (sub_nonneg.mpr h) (by norm_num)) (by ring) (hc h h')
      (row_node_2 hY) (row_node_3 hY) (h8 h) (by norm_num) (by norm_num)
  · intro h h'
    exact row_chord hY' hK hd (by norm_num) (by norm_num)
      (div_nonneg (sub_nonneg.mpr h') (by norm_num))
      (div_nonneg (sub_nonneg.mpr h) (by norm_num)) (by ring) (hf h h')
      (row_node_3 hY) (row_node_4 hY) (h10 h) (by norm_num) (by norm_num)
  · intro h
    exact row_chord hY' hK hd (by norm_num) (by norm_num)
      (div_nonneg (sub_nonneg.mpr hy') (by norm_num))
      (div_nonneg (sub_nonneg.mpr h) (by norm_num)) (by ring) (hg h)
      (row_node_4 hY) (row_node_5 hY) (h10 (by linarith only [h])) (by norm_num) (by norm_num)

end HarmonicMap
