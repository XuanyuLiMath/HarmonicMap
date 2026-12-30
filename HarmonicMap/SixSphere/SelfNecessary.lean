module

public import HarmonicMap.SixSphere.SelfRows
public import HarmonicMap.SixSphere.SelfRowLower
public import HarmonicMap.SixSphere.SelfRowEnvelope
public import HarmonicMap.SixSphere.SelfUpperH

/-!
# Row I before the chord estimates

III.1.8, `main.tex` lines 6319–6382. The maximum over the even mass
proportion is evaluated at the explicit upper bound (23). This gives
(24) with the exact envelope, before the final interpolation.
-/

open Metric

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)

/-- The scalar cubic multiplier in (GC) in the initial range of axes. -/
theorem self_cubic_multiplier {x : Fin 7 → ℝ} (hX : ∀ i, x i ≤ 2.963) :
    7 / 11 + 14 / 99 * ((∑ i, x i * (x i - 1) ^ 2) / (7 * spread x)) ≤ 1.056 := by
  have h : (∑ i, x i * (x i - 1) ^ 2) / (7 * spread x) ≤ 2.963 := by
    rcases (spread_nonneg x).eq_or_lt with hd | hd
    · rw [← hd]; norm_num
    rw [div_le_iff₀ (by positivity), spread, mul_div_cancel₀ _ (by norm_num : (7 : ℝ) ≠ 0),
      Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hX i) (sq_nonneg _)
  linarith

private theorem row_one_increasing {H K d : ℝ} (hH : 0.3818 ≤ H) (hd : d ≤ 1.51) (hk : H ≤ K) :
    let P := 101.5 * (0.098 * d + 0.036)
    let W := fun x => 10 * x - 5.53 + P / (12 * x + 2.04 - 0.242 * d)
    (max (W H) 0 + 0.845 * d) / 8 ≤ (max (W K) 0 + 0.845 * d) / 8 := by
  intro P W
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
  have hw : W H ≤ W K := by
    unfold W
    unfold a b at h
    linarith only [h]
  exact div_le_div_of_nonneg_right (add_le_add_left (max_le_max_right _ hw) _) (by norm_num)

private theorem row_one_finish {L F rhs e p B V T d z : ℝ}
    (he : 0 ≤ e) (hl : L ≤ F - rhs) (hp : p + V * B ≤ T)
    (hc : F + ((5.45 - 0.806 * d + 0.74 * z + 1.45 * z ^ 2) - 3) * e ≤
        rhs + (1 + 6 * e) * (p + V * B)) :
    L ≤ T + (3 + 6 * T - 5.45 + 0.806 * d - 0.74 * z - 1.45 * z ^ 2) * e := by
  linarith only [hl, hc, mul_le_mul_of_nonneg_left hp (show 0 ≤ 1 + 6 * e by positivity)]

/-- **(24)** with the envelope before linear interpolation. The common endpoint
of the two projection estimates accepts either value of Y. -/
theorem self_row_one_necessary {u : 𝔼 → 𝔼} (hu : IsStableLink 6 6 u)
    {e : OrthonormalBasis (Fin 7) ℝ 𝔼} {x : Fin 7 → ℝ} (hF : IsSingularFrame u e x)
    (hs : 0.704 < firstHarmonicMass u) (ht : 6 < linkEnergy u)
    (ht' : linkEnergy u - 6 < 1.8) (hZ : (sixHarmonics u x).Z₀ < 2.323)
    (hX : x 0 ≤ 2.963) (hd : spread x ≤ 1.51)
    {Y : ℝ} (hY : (spread x ≤ 1.35 ∧ Y = 0.030) ∨ Y = 0.097) (hd' : 0.75 ≤ spread x) :
    let D := sixHarmonics u x
    let d := spread x
    let z := D.z
    let y := max 0.60 z
    let H := 0.3818 + 0.00558 * y + 0.02509 * max (y / 1.8 - 1) 0 +
      0.06667 / (1 - 0.241 * y) * min (y / (1 - 8 * y / 27)) 3.858 + 0.03357 * d
    let B := (max (10 * H - 5.53 + 101.5 * (0.098 * d + 0.036) /
      (12 * H + 2.04 - 0.242 * d)) 0 + 0.845 * d) / 8
    let T := if B ≤ Y + 0.394 then Y + (B + 0.394 - Y) ^ 2 / 1.576 else B
    1.2 / (1 - 0.2407 * z) - 1.6252 - 0.0056 * z + 0.3177 / z
      + (0.4868 / z - 0.0336) * (d - 0.75) ≤
        T + (3 + 6 * T - 5.45 + 0.806 * d - 0.74 * z - 1.45 * z ^ 2) * D.eStar := by
  intro D d z y H B T
  obtain ⟨hs0, hz, hz', -, he, -, hr, hw, hzw, hzt⟩ :=
    self_row_data (x := x) hu.toIsSmoothLink hs ht hZ
  obtain ⟨hx, -, -⟩ := frame_facts hF hs0
  have hc := coupled_sixHarmonics hu.toIsSmoothLink hF hs0 ht (hx 0)
  have hd0 : 0 ≤ d := spread_nonneg x
  have hw' : D.w ≤ 0.421 := by
    change (1 - firstHarmonicMass u) / firstHarmonicMass u ≤ 0.421
    rw [div_le_iff₀ (show 0 < firstHarmonicMass u from hs0)]
    linarith only [hs]
  have ho := (self_row_odd_coefficient 0.30 0.02 (t := (sixHarmonics u x).t)
    hz hz' hr hd0 (sub_pos.mpr ht).le ht' hX).1 rfl rfl
  rw [hzw] at ho
  have hupp := (self_upper_h 0.30 0.02 hz hz'.le hw hw' (hzt.trans_lt ht') hd0).1 rfl rfl
  rw [hzt, ← ho.1] at hupp
  have hw'' : D.w ≤ D.z * (1 / 8 + 1.75 * D.eStar) := hc.w_le.trans_eq (by ring)
  have ha := (self_mean_rows 0.30 0.02 hz hz'.le he hw hw'' hd0).1
  rw [hzt] at ha
  have hG : 0 ≤ 0.36 + 3 * (0.02 : ℝ) / 11 +
      0.30 * (2.5 * (2.25 * (1 - 0.56) ^ 2) - 0.56 * (4.5 - 7.1 * 0.56)) := by norm_num
  have hmono := row_one_increasing
    (le_trans (le_trans ha (le_add_of_nonneg_right
      (div_nonneg (mul_nonneg hG hd0) (by norm_num)))) ho.1.ge) hd hupp
  have hY' : Y ≤ 0.097 := by rcases hY with ⟨-, rfl⟩ | rfl <;> norm_num
  have hb : 0 ≤ B := div_nonneg (add_nonneg (le_max_right _ _) (by positivity)) (by norm_num)
  have hp := (add_le_add_right (mul_le_mul_of_nonneg_left hmono hc.v_nonneg) _).trans
    ((self_row_envelope hY' hb).1 D.vStar hc.v_nonneg hc.v_le)
  have hJ := self_cubic_multiplier (x := x) fun i => (hF.antitone (Fin.zero_le i)).trans hX
  exact row_one_finish he (self_row_lower (div_pos (sub_pos.mpr ht) hs0) hz'.le hd' hJ)
    hp (self_comparison_one hu hF hs ht ht' hZ hX hd hY)

end HarmonicMap
