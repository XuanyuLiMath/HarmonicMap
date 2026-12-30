module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# III.1.8. The four chords in the second comparison

Compare the interpolated values directly with the tangents of the
reciprocal terms at the left endpoints. The numerator of the second
reciprocal is at most 0.17385 after using `A_* ≥ 0.80d` in the lower bound.
-/

public section

namespace HarmonicMap

private theorem second_reciprocal {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (2 * y - x) / y ^ 2 ≤ 1 / x := by
  rw [div_le_div_iff₀ (sq_pos_of_pos hy) hx]
  linarith only [sq_nonneg (x - y)]

private theorem second_tangent {z d a : ℝ} (ha : 0 < a) (haz : a ≤ z) (hz : z ≤ 2.323)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) :
    1.68 * ((2 * (1 - 0.2407 * a) - (1 - 0.2407 * z)) / (1 - 0.2407 * a) ^ 2)
      - 2.0422 - 0.00782 * z + (0.047 * d + 0.2464 * d ^ 2) / a
      - 0.17385 * (z - a) / a ^ 2 - 0.03978 * d ≤
    1.68 / (1 - 0.2407 * z) - 2.0422 - 0.00782 * z
      + ((0.047 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.03978) * d := by
  have hz0 := lt_of_lt_of_le ha haz
  have h₁ := second_reciprocal (by linarith only [hz] : 0 < 1 - 0.2407 * z)
    (by linarith only [haz, hz] : 0 < 1 - 0.2407 * a)
  have h₂ := second_reciprocal hz0 ha
  have hs : 0.80 * d ≤ 21 * d / (9 + 23 * d) := by
    rw [le_div_iff₀ (by positivity)]
    linarith only [mul_nonneg hd (sub_nonneg.mpr hd')]
  let N := 0.047 * d + 0.2464 * d ^ 2
  have hn : 0 ≤ N := by unfold N; positivity
  have hN : N ≤ 0.17385 := by
    unfold N
    linarith only [hd', mul_nonneg hd (sub_nonneg.mpr hd')]
  have hq : N / a - 0.17385 * (z - a) / a ^ 2 ≤ N * (1 / z) := by
    have he : N / a - N * (z - a) / a ^ 2 = N * ((2 * a - z) / a ^ 2) := by
      field_simp
      ring
    have hc := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hN (sub_nonneg.mpr haz)) (sq_nonneg a)
    exact (sub_le_sub_left hc _).trans (he.trans_le (mul_le_mul_of_nonneg_left h₂ hn))
  have hb := mul_le_mul_of_nonneg_right hs (div_nonneg hd hz0.le)
  unfold N at hq
  ring_nf at h₁ hq hb ⊢
  linarith only [h₁, hq, hb]

/-- The four interpolants in the first exclusion of (G2) are strictly below
`B₂`. In every interval, the lower bound in (MM2) pays the three additional
costs from the mean and the interpolation. -/
theorem self_second_tangents {z d : ℝ} (hz : 0.94 ≤ z) (hz' : z ≤ 2.323)
    (hd : 0 ≤ d) (hd' : d ≤ 0.75) :
    let B := 1.68 / (1 - 0.2407 * z) - 2.0422 - 0.00782 * z
      + ((0.047 + 0.308 * (21 * d / (9 + 23 * d))) / z - 0.03978) * d
    let T₀ := (1 - d / 0.75) * 0.067 + d / 0.75 * 0.227
    let T₁ := (1 - d / 0.75) * 0.121 + d / 0.75 * 0.323
    let T₂ := (1 - d / 0.75) * 0.269 + d / 0.75 * 0.494
    let T₃ := (1 - d / 0.75) * 0.558 + d / 0.75 * 0.775
    let T₄ := (1 - d / 0.75) * 0.800 + d / 0.75 * 1.007
    (z ≤ 1.20 →
      let chord := (1.20 - z) / 0.26 * T₀ + (z - 0.94) / 0.26 * T₁
      chord < B ∧ 2.7 * 1.8 + 3.6 + 6 * chord + 0.216 * 2.323 ≤
        8.81 - 1.13 * d + 1.036 * z + 2.03 * z ^ 2) ∧
    (1.20 ≤ z → z ≤ 1.50 →
      let chord := (1.50 - z) / 0.30 * T₁ + (z - 1.20) / 0.30 * T₂
      chord < B ∧ 2.7 * 1.8 + 3.6 + 6 * chord + 0.216 * 2.323 ≤
        8.81 - 1.13 * d + 1.036 * z + 2.03 * z ^ 2) ∧
    (1.50 ≤ z → z ≤ 1.80 →
      let chord := (1.80 - z) / 0.30 * T₂ + (z - 1.50) / 0.30 * T₃
      chord < B ∧ 2.7 * 1.8 + 3.6 + 6 * chord + 0.216 * 2.323 ≤
        8.81 - 1.13 * d + 1.036 * z + 2.03 * z ^ 2) ∧
    (1.80 ≤ z →
      let chord := (2.323 - z) / 0.523 * T₃ + (z - 1.80) / 0.523 * T₄
      chord < B ∧ 2.7 * 1.8 + 3.6 + 6 * chord + 0.216 * 2.323 ≤
        8.81 - 1.13 * d + 1.036 * z + 2.03 * z ^ 2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hb
    have h := second_tangent (by norm_num) hz hz' hd hd'
    have h₀ := mul_nonneg (sub_nonneg.mpr hz) hd
    have h₁ := mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hd')
    ring_nf at h ⊢
    constructor
    · linarith only [h, hz, hb, hd, hd', h₀, h₁, sq_nonneg (d - 0.39)]
    · linarith only [hz, hb, hd, hd', h₀, h₁, sq_nonneg (z - 0.94)]
  · intro ha hb
    have h := second_tangent (by norm_num) ha hz' hd hd'
    have h₀ := mul_nonneg (sub_nonneg.mpr ha) hd
    have h₁ := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd')
    ring_nf at h ⊢
    constructor
    · linarith only [h, ha, hb, hd, hd', h₀, h₁, sq_nonneg (d - 0.66)]
    · linarith only [ha, hb, hd, hd', h₀, h₁, sq_nonneg (z - 1.20)]
  · intro ha hb
    have h := second_tangent (by norm_num) ha hz' hd hd'
    have h₀ := mul_nonneg (sub_nonneg.mpr ha) hd
    have h₁ := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd')
    ring_nf at h ⊢
    constructor
    · linarith only [h, ha, hb, hd, hd', h₀, h₁, sq_nonneg (d - 0.94)]
    · linarith only [ha, hb, hd, hd', h₀, h₁, sq_nonneg (z - 1.50)]
  · intro ha
    have h := second_tangent (by norm_num) ha hz' hd hd'
    have h₀ := mul_nonneg (sub_nonneg.mpr ha) hd
    have h₁ := mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hd')
    ring_nf at h ⊢
    constructor
    · linarith only [h, ha, hz', hd, hd', h₀, h₁, sq_nonneg (d - 1.11)]
    · linarith only [ha, hz', hd, hd', h₀, h₁, sq_nonneg (z - 1.80)]

end HarmonicMap
