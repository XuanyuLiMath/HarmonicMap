module

public import HarmonicMap.SixSphere.SelfRowEnvelope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Interpolation of the row I budget

III.1.8, `main.tex` lines 6330–6364. At the reference spread the budget
is convex in `H`. Increasing the spread along (23) increases the denominator
of (22), so its value at the reference spread controls the increment.
-/

public section

namespace HarmonicMap

local notation "rowW" => (fun H d : ℝ => 10 * H - 5.53 +
  101.5 * (0.098 * d + 0.036) / (12 * H + 2.04 - 0.242 * d))
local notation "rowB" => (fun H d : ℝ => (max (rowW H d) 0 + 0.845 * d) / 8)
local notation "rowT" => (fun Y B : ℝ =>
  ite (B ≤ Y + 0.394) (Y + (B + 0.394 - Y) ^ 2 / 1.576) B)

private theorem budget_nonneg (H : ℝ) {d : ℝ} (hd : 0 ≤ d) : 0 ≤ rowB H d :=
  div_nonneg (add_nonneg (le_max_right _ _) (mul_nonneg (by norm_num) hd)) (by norm_num)

/-- In row I the cost (22) increases with the coefficient `H`. -/
theorem self_budget_mono {H K d : ℝ} (hH : 0.3818 ≤ H) (hd : d ≤ 1.51) (hk : H ≤ K) :
    rowB H d ≤ rowB K d := by
  let P := 101.5 * (0.098 * d + 0.036)
  let a := 12 * H + 2.04 - 0.242 * d
  let b := 12 * K + 2.04 - 0.242 * d
  have ha : 6 ≤ a := by unfold a; linarith only [hd, hH]
  have hb : 6 ≤ b := by unfold b; linarith only [hd, hH, hk]
  have ha0 : 0 < a := by linarith only [ha]
  have hb0 : 0 < b := by linarith only [hb]
  have hp : 12 * P ≤ 10 * a * b := by
    unfold P
    linarith only [hd, mul_le_mul ha hb (by norm_num) ha0.le]
  have h : P / a - P / b ≤ 10 * (K - H) := by
    rw [div_sub_div _ _ ha0.ne' hb0.ne', div_le_iff₀ (mul_pos ha0 hb0)]
    have he : b = a + 12 * (K - H) := by unfold a b; ring
    linarith only [mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr hk),
      congrArg (P * ·) he]
  have hw : 10 * H - 5.53 + P / a ≤ 10 * K - 5.53 + P / b := by linarith only [h]
  exact div_le_div_of_nonneg_right (add_le_add_left (max_le_max_right _ hw) _) (by norm_num)

private theorem budget_reciprocal {P x y a b : ℝ} (hp : 0 ≤ P) (hx : 0 < x) (hy : 0 < y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    P / (a * x + b * y) ≤ a * (P / x) + b * (P / y) := by
  have hm : 0 < a * x + b * y := by
    have h := add_le_add (mul_le_mul_of_nonneg_left (min_le_left x y) ha)
      (mul_le_mul_of_nonneg_left (min_le_right x y) hb)
    rw [← add_mul, hab, one_mul] at h
    exact lt_of_lt_of_le (lt_min hx hy) h
  rw [← mul_div_assoc, ← mul_div_assoc, div_add_div _ _ hx.ne' hy.ne',
    div_le_div_iff₀ hm (mul_pos hx hy)]
  linarith only [congrArg (fun r => P * r ^ 2 * x * y) hab,
    mul_nonneg (mul_nonneg hp (mul_nonneg ha hb)) (sq_nonneg (x - y))]

/-- Convexity of the row I maximum as a function of `H` at the reference spread. -/
theorem self_budget_chord {Y H K a b : ℝ} (hY : Y ≤ 0.097) (hH : 0.3818 ≤ H)
    (hK : 0.3818 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    rowT Y (rowB (a * H + b * K) 0.75) ≤
      a * rowT Y (rowB H 0.75) + b * rowT Y (rowB K 0.75) := by
  have hw : rowW (a * H + b * K) 0.75 ≤ a * rowW H 0.75 + b * rowW K 0.75 := by
    have h := budget_reciprocal
      (by norm_num : (0 : ℝ) ≤ 101.5 * (0.098 * 0.75 + 0.036))
      (by linarith only [hH] : 0 < 12 * H + 2.04 - 0.242 * 0.75)
      (by linarith only [hK] : 0 < 12 * K + 2.04 - 0.242 * 0.75) ha hb hab
    rw [show a * (12 * H + 2.04 - 0.242 * 0.75) + b * (12 * K + 2.04 - 0.242 * 0.75) =
        12 * (a * H + b * K) + 2.04 - 0.242 * 0.75 by linarith only [hab]] at h
    linarith only [h, hab]
  have hm : max (rowW (a * H + b * K) 0.75) 0 ≤
      a * max (rowW H 0.75) 0 + b * max (rowW K 0.75) 0 :=
    max_le (hw.trans (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
      (add_nonneg (mul_nonneg ha (le_max_right _ _)) (mul_nonneg hb (le_max_right _ _)))
  have h : rowB (a * H + b * K) 0.75 ≤ a * rowB H 0.75 + b * rowB K 0.75 := by
    linarith only [hm, hab]
  exact (self_row_envelope_mono hY (budget_nonneg _ (by norm_num)) h).1.trans
    (self_row_envelope_convex hY (budget_nonneg _ (by norm_num))
      (budget_nonneg _ (by norm_num)) ha hb hab)

/-- The slope bound from (22) and (23) also holds for the maximized cost. -/
theorem self_budget_increment {Y H d : ℝ} (hY : Y ≤ 0.097) (hH : 0.3818 ≤ H)
    (hd : 0.75 ≤ d) :
    rowT Y (rowB (H + 0.03357 * (d - 0.75)) d) ≤ rowT Y (rowB H 0.75) +
      ((0.3357 + 0.845 + 9.947 / (12 * H + 2.04 - 0.242 * 0.75)) / 8) * (d - 0.75) := by
  let K := H + 0.03357 * (d - 0.75)
  let D := 12 * H + 2.04 - 0.242 * 0.75
  let L := (0.3357 + 0.845 + 9.947 / D) / 8
  have hD : 0 < D := by unfold D; linarith only [hH]
  have hd0 : 0 ≤ d := by linarith only [hd]
  have hinc : D ≤ 12 * K + 2.04 - 0.242 * d := by unfold D K; linarith only [hd]
  have hfrac := div_le_div_of_nonneg_left
    (by linarith only [hd] : 0 ≤ 101.5 * (0.098 * d + 0.036)) hD hinc
  have hw : rowW K d ≤ rowW H 0.75 + (0.3357 + 9.947 / D) * (d - 0.75) := by
    refine (add_le_add_right hfrac (10 * K - 5.53)).trans_eq ?_
    dsimp only [K, D]
    ring
  have hc : 0 ≤ 9.947 / D := div_nonneg (by norm_num) hD.le
  have hm : max (rowW K d) 0 ≤ max (rowW H 0.75) 0 + (0.3357 + 9.947 / D) * (d - 0.75) :=
    max_le (hw.trans (add_le_add_left (le_max_left _ _) _))
      (add_nonneg (le_max_right _ _)
        (mul_nonneg (add_nonneg (by norm_num) hc) (sub_nonneg.mpr hd)))
  have hL : 0 ≤ L * (d - 0.75) :=
    mul_nonneg (div_nonneg (add_nonneg (by norm_num) hc) (by norm_num)) (sub_nonneg.mpr hd)
  have h : rowB K d ≤ rowB H 0.75 + L * (d - 0.75) := by
    unfold L
    linarith only [hm]
  apply (self_row_envelope_mono hY (budget_nonneg K hd0) h).1.trans
  have he := (self_row_envelope_mono hY (budget_nonneg H (by norm_num : (0 : ℝ) ≤ 0.75))
    (le_add_of_nonneg_right hL)).2
  rw [add_sub_cancel_left] at he
  exact sub_le_iff_le_add'.mp he

end HarmonicMap
