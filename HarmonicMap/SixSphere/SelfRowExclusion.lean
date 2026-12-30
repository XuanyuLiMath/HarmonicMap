module

public import HarmonicMap.SixSphere.SelfRowTangents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Exclusion of the first spread interval

III.1.8, `main.tex` lines 6384–6435. At low energies the expression
is affine in the mean parameter. A common upper line through the outer
endpoints of the larger column suffices at e = .2. Above 1.2 the
mean coefficient is negative.
-/

public section

namespace HarmonicMap

private theorem row_one_endpoint {e F T c : ℝ} (he : 0 ≤ e) (he' : e ≤ 0.2)
    (h₀ : T < F) (h₁ : T + c * 0.2 < F) : T + c * e < F := by
  rcases le_total c 0 with h | h
  · exact lt_of_le_of_lt (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h he)) h₀
  exact lt_of_le_of_lt (add_le_add_right (mul_le_mul_of_nonneg_left he' h) _) h₁

private theorem row_one_middle {z d B m T : ℝ} (hz : 0.60 ≤ z) (hz' : z ≤ 1.20)
    (hd : 0.75 ≤ d) (hd' : d ≤ 1.51)
    (hT : T ≤ 0.15 + 0.134 * z + 0.336 * (d - 0.75))
    (h₀ : 0.228 + 0.025 * z ≤ B)
    (h₁ : 0.876 + 0.14 * z ≤ B + m * (1.51 - 0.75) + 0.148 * z + 0.29 * z ^ 2) :
    T + (3 + 6 * T - 5.45 + 0.806 * d - 0.74 * z - 1.45 * z ^ 2) * 0.2
      < B + m * (d - 0.75) := by
  let gap := fun x : ℝ => B + m * (x - 0.75) + 0.148 * z + 0.29 * z ^ 2
    - (2.2 * (0.15 + 0.134 * z + 0.336 * (x - 0.75)) - 0.49 + 0.1612 * x)
  have ha : 0 < gap 0.75 := by
    unfold gap
    linarith only [hz, hz', h₀, sq_nonneg (z - 0.60)]
  have hb : 0 < gap 1.51 := by
    unfold gap
    linarith only [hz', h₁]
  have hg : 0 < gap d := by
    by_cases hs : 2.2 * 0.336 + 0.1612 ≤ m
    · unfold gap at *
      linarith only [ha, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hd)]
    · unfold gap at *
      linarith only [hb, mul_nonneg (sub_nonneg.mpr (le_of_not_ge hs)) (sub_nonneg.mpr hd')]
  unfold gap at hg
  linarith only [hg, hT]

private theorem row_one_large {z d T : ℝ} (hz : 1.20 ≤ z) (hd : d ≤ 1.51)
    (hT : T ≤ 0.310 + 0.63 * (z - 1.20) + 0.288 * 0.76) :
    3 + 6 * T - 5.45 + 0.806 * d - 0.74 * z - 1.45 * z ^ 2 ≤ 0 := by
  linarith only [hz, hd, hT, sq_nonneg (z - 1.20)]

private theorem row_one_slope {z k : ℝ} (hz : 0 < z) (h : (k + 0.0336) * z ≤ 0.4868) :
    k ≤ 0.4868 / z - 0.0336 := by
  rw [le_sub_iff_add_le, le_div_iff₀ hz]
  exact h

/-- The five chord bounds are incompatible with (24) on the initial region. -/
theorem self_row_exclusion {z d e T Y : ℝ} (hz : 0 < z) (hz' : z ≤ 2.323)
    (hd : 0.75 ≤ d) (hd' : d ≤ 1.51) (he : 0 ≤ e) (he' : e ≤ 0.2)
    (hY : Y = 0.030 ∨ 1.35 ≤ d) (hT :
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
      + 0.270 * (d - 0.75))) :
    T + (3 + 6 * T - 5.45 + 0.806 * d - 0.74 * z - 1.45 * z ^ 2) * e <
      1.2 / (1 - 0.2407 * z) - 1.6252 - 0.0056 * z + 0.3177 / z
        + (0.4868 / z - 0.0336) * (d - 0.75) := by
  obtain ⟨h0, h1, h2, h3, h4, -, h6, h7⟩ := self_row_tangents hz hz'
  simp only [div_eq_mul_inv, show (0.30 : ℝ)⁻¹ = 10 / 3 by norm_num,
    show (0.523 : ℝ)⁻¹ = 1000 / 523 by norm_num] at hT
  rcases le_total z 0.60 with hz0 | hz0
  · simp only [max_eq_left hz0] at hT
    have ht := hT.1 (by norm_num)
    have ht' : T ≤ 0.230 + 0.336 * (d - 0.75) := by
      split_ifs at ht <;> linarith only [ht]
    have hs := mul_le_mul_of_nonneg_right
      (row_one_slope (k := 0.777) hz (by linarith only [hz0])) (sub_nonneg.mpr hd)
    exact row_one_endpoint he he' (by linarith only [ht', h0 hz0, hs, hd])
      (by linarith only [ht', h0 hz0, hs, hd', hz, sq_nonneg z])
  simp only [max_eq_right hz0] at hT
  obtain ⟨ha, hb, hc, hf, hg⟩ := hT
  rcases le_total z 1.20 with hz1 | hz1
  · apply row_one_endpoint he he'
    · have hs := mul_le_mul_of_nonneg_right
        (row_one_slope (k := 0.372) hz (by linarith only [hz1])) (sub_nonneg.mpr hd)
      by_cases h : Y = 0.030
      · rcases le_total z 0.90 with hz2 | hz2
        · have ht := ha hz2
          simp only [ite_eq_left h] at ht
          linarith only [ht, h1, hs, hz2, hz0, hd]
        · have ht := hb hz2 hz1
          simp only [ite_eq_left h] at ht
          linarith only [ht, h2, hs, hz2, hz1, hd]
      · have hd2 := hY.resolve_left h
        rcases le_total z 0.90 with hz2 | hz2
        · have ht := ha hz2
          simp only [ite_eq_right h] at ht
          linarith only [ht, h1, hs, hz2, hz0, hd2]
        · have ht := hb hz2 hz1
          simp only [ite_eq_right h] at ht
          linarith only [ht, h2, hs, hz2, hz1, hd2]
    · refine row_one_middle hz0 hz1 hd hd' ?_ h1 h6
      rcases le_total z 0.90 with hz2 | hz2
      · have ht := ha hz2
        split_ifs at ht <;> linarith only [ht, hz0, hz2]
      · have ht := hb hz2 hz1
        split_ifs at ht <;> linarith only [ht, hz1, hz2]
  have hu : T ≤ 0.310 + 0.63 * (z - 1.20) + 0.288 * 0.76 := by
    rcases le_total z 1.50 with hz2 | hz2
    · have ht := hc hz1 hz2
      split_ifs at ht <;> linarith only [ht, hd', hz1, hz2]
    rcases le_total z 1.80 with hz3 | hz3
    · linarith only [hf hz2 hz3, hd', hz2, hz3]
    linarith only [hg hz3, hd', hz3]
  apply lt_of_le_of_lt
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (row_one_large hz1 hd' hu) he))
  rcases le_total z 1.50 with hz2 | hz2
  · have hs := mul_le_mul_of_nonneg_right
      (row_one_slope (k := 0.288) hz (by linarith only [hz2])) (sub_nonneg.mpr hd)
    have ht := hc hz1 hz2
    split_ifs at ht <;> linarith only [ht, hs, hz1, hz2, h3]
  rcases le_total z 1.80 with hz3 | hz3
  · have hs := mul_le_mul_of_nonneg_right
      (row_one_slope (k := 0.236) hz (by linarith only [hz3])) (sub_nonneg.mpr hd)
    linarith only [hf hz2 hz3, hs, h4, hd', hz2, hz3]
  linarith only [hg hz3, h7 (by linarith only [hz3]) d hd hd', hd', hz3]

end HarmonicMap
