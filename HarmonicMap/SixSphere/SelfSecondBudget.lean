module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The second budget in (22)

III.1.8, `main.tex` lines 6447–6504. We use the same chord inequality
for a constant numerator and for an increasing numerator with a decreasing
denominator. The latter case applies when interpolating in the spread.
-/

public section

namespace HarmonicMap

local notation "rowP" => (fun d : ℝ => 166 * (0.098 * d + 0.036))
local notation "rowD" => (fun H d : ℝ => 12 * H + 4.15 - 0.48 * d)
local notation "rowW" => (fun H d : ℝ => 10 * H - 7.73 + rowP d / rowD H d)
local notation "rowB" => (fun H d : ℝ => (max (rowW H d) 0 + 1.02 * d) / 8)

/-- Monotonicity of the second row of (22) in the height `H`. -/
theorem self_second_budget_mono {H K d : ℝ} (hH : 0.53452 ≤ H) (_hd : 0 ≤ d)
    (hd' : d ≤ 0.75) (hHK : H ≤ K) : rowB H d ≤ rowB K d := by
  have hx : 10 ≤ rowD H d := by linarith only [hH, hd']
  have hy : 10 ≤ rowD K d := by linarith only [hH, hHK, hd']
  have hx0 : 0 < rowD H d := by linarith only [hx]
  have hy0 : 0 < rowD K d := by linarith only [hy]
  have hp : 12 * rowP d ≤ 10 * rowD H d * rowD K d := by
    linarith only [hd', mul_le_mul hx hy (by norm_num) hx0.le]
  have hw : rowW H d ≤ rowW K d := by
    have h : rowP d / rowD H d - rowP d / rowD K d ≤ 10 * (K - H) := by
      rw [div_sub_div _ _ hx0.ne' hy0.ne', div_le_iff₀ (mul_pos hx0 hy0)]
      linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hHK)]
    linarith only [h]
  exact div_le_div_of_nonneg_right (add_le_add_left (max_le_max_right _ hw) _) (by norm_num)

private theorem second_fraction_chord {P Q x y a b : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : 0 ≤ (x - y) * (Q * x - P * y)) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * P + b * Q) / (a * x + b * y) ≤ a * (P / x) + b * (Q / y) := by
  have hm : 0 < a * x + b * y := by
    have hmin := add_le_add (mul_le_mul_of_nonneg_left (min_le_left x y) ha)
      (mul_le_mul_of_nonneg_left (min_le_right x y) hb)
    rw [← add_mul, hab, one_mul] at hmin
    exact lt_of_lt_of_le (lt_min hx hy) hmin
  rw [← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ hx.ne' hy.ne',
    div_le_div_iff₀ hm (mul_pos hx hy)]
  linarith only [congrArg (fun r => (a * P + b * Q) * r * x * y) hab,
    mul_nonneg (mul_nonneg ha hb) h]

private theorem second_budget_mix {H K d e a b : ℝ} (hx : 0 < rowD H d) (hy : 0 < rowD K e)
    (h : 0 ≤ (rowD H d - rowD K e) * (rowP e * rowD H d - rowP d * rowD K e))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    rowB (a * H + b * K) (a * d + b * e) ≤ a * rowB H d + b * rowB K e := by
  have hw : rowW (a * H + b * K) (a * d + b * e) ≤ a * rowW H d + b * rowW K e := by
    have hf := second_fraction_chord hx hy h ha hb hab
    rw [show a * rowP d + b * rowP e = rowP (a * d + b * e) by linarith only [hab],
      show a * rowD H d + b * rowD K e = rowD (a * H + b * K) (a * d + b * e)
        by linarith only [hab]] at hf
    linarith only [hf, hab]
  have hm : max (rowW (a * H + b * K) (a * d + b * e)) 0 ≤
      a * max (rowW H d) 0 + b * max (rowW K e) 0 :=
    max_le (hw.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  linarith only [hm]

/-- The row II budget is convex in the height at fixed spread. -/
theorem self_second_budget_chord {H K d a b : ℝ} (hH : 0.53452 ≤ H) (hK : 0.53452 ≤ K)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    rowB (a * H + b * K) d ≤ a * rowB H d + b * rowB K d := by
  have hp : 0 ≤ rowP d := by linarith only [hd]
  have h := second_budget_mix (H := H) (K := K) (d := d) (e := d)
    (by linarith only [hH, hd']) (by linarith only [hK, hd'])
    (by rw [← mul_sub, mul_left_comm, ← sq]; exact mul_nonneg hp (sq_nonneg _)) ha hb hab
  rwa [← add_mul, hab, one_mul] at h

/-- The chord in the spread after substituting the row II coefficient in (23). -/
theorem self_second_budget_spread {H d : ℝ} (hH : 0.53452 ≤ H) (hd : 0 ≤ d) (hd' : d ≤ 0.75) :
    rowB (H + 0.03978 * d) d ≤
      (1 - d / 0.75) * rowB H 0 + d / 0.75 * rowB (H + 0.03978 * 0.75) 0.75 := by
  have ha : 0 ≤ 1 - d / 0.75 := sub_nonneg.mpr ((div_le_one (by norm_num)).mpr hd')
  have hb : 0 ≤ d / 0.75 := div_nonneg hd (by norm_num)
  have h := second_budget_mix (H := H) (K := H + 0.03978 * 0.75) (d := 0) (e := 0.75)
    (by linarith only [hH]) (by linarith only [hH])
    (mul_nonneg (by linarith) (by linarith only [hH])) ha hb (by ring)
  rwa [show (1 - d / 0.75) * H + d / 0.75 * (H + 0.03978 * 0.75) =
      H + 0.03978 * d by ring,
    show (1 - d / 0.75) * 0 + d / 0.75 * 0.75 = d by ring] at h

/-- Below `z = 0.94` the variance payment is kept separate in the second comparison. -/
theorem self_second_budget_low {H d : ℝ} (hH : 0.53452 ≤ H) (hH' : H ≤ 0.700 + 0.03978 * d)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) : rowB H d - 1.02 * d / 8 ≤ 0.172 * d := by
  have h := (self_second_budget_mono hH hd hd' hH').trans
    (self_second_budget_spread (by norm_num) hd hd')
  have h₀ : rowB 0.700 0 = 0 := by norm_num [max_def]
  have h₁ : rowB (0.700 + 0.03978 * 0.75) 0.75 ≤ 0.224 := by norm_num [max_def]
  rw [h₀, mul_zero, zero_add] at h
  have hb := h.trans (mul_le_mul_of_nonneg_left h₁ (div_nonneg hd (by norm_num)))
  rw [show d / 0.75 = 4 * d / 3 by ring] at hb
  linarith only [hb, hd]

end HarmonicMap
