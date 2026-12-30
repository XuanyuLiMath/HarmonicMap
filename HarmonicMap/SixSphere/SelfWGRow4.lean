module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 4 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0.25, 0.40].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_4 {x : ℝ} (h₀ : 0.25 ≤ x) (h₁ : x ≤ 0.40) :
    selfWGHeight false x 0.60 11 15.80 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 11 - selfWGD false x =
        0.1 + (6200 * (0.40 - x) ^ 2 +
          12760 * (x - 0.25) * (0.40 - x) +
          6488 * (x - 0.25) ^ 2) / 45 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((15.80 - 11) * 11 - 44.88 * (1 - x)) =
        3190 * (0.40 - x) / 25 + 4312 * (x - 0.25) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (11 - selfWGD false x) * (
          10 * ((15.80 - 11) * 11 - 44.88 * (1 - x)) -
          11 * (selfWGG false x - 1.63 * 11)) -
        11 * 0.60 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (23000384000 * (0.40 - x) ^ 5 +
          105062359600 * (x - 0.25) * (0.40 - x) ^ 4 +
          194124212480 * (x - 0.25) ^ 2 * (0.40 - x) ^ 3 +
          182133712640 * (x - 0.25) ^ 3 * (0.40 - x) ^ 2 +
          87116018176 * (x - 0.25) ^ 4 * (0.40 - x) +
          17043986432 * (x - 0.25) ^ 5) / 1215 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_4 {x : ℝ} (h₀ : 0.25 ≤ x) (h₁ : x ≤ 0.40) :
    selfWGHeight true x 1.67 16 22.80 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 16 - selfWGD true x =
        0.1 + (1750 * (0.40 - x) ^ 2 +
          3530 * (x - 0.25) * (0.40 - x) +
          1772 * (x - 0.25) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((22.80 - 16) * 16 - 44.88 * (1 - x)) =
        37570 * (0.40 - x) / 75 + 40936 * (x - 0.25) / 75 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (16 - selfWGD true x) * (
          10 * ((22.80 - 16) * 16 - 44.88 * (1 - x)) -
          16 * (selfWGG true x - 1.63 * 16)) -
        16 * 1.67 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (897793088000 * (0.40 - x) ^ 5 +
          3692206009600 * (x - 0.25) * (0.40 - x) ^ 4 +
          5918775814400 * (x - 0.25) ^ 2 * (0.40 - x) ^ 3 +
          4579622938112 * (x - 0.25) ^ 3 * (0.40 - x) ^ 2 +
          1682619956224 * (x - 0.25) ^ 4 * (0.40 - x) +
          227356676096 * (x - 0.25) ^ 5) / 6075 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 4. -/
theorem self_wg_row_4 {x : ℝ} (h₀ : 0.25 ≤ x) (h₁ : x ≤ 0.40) :
    0.066 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.069 ∧ selfWGRho x ≤ 0.098 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.098 ∧
    selfWGHeight false x 0.60 11 15.80 ∧ selfWGHeight true x 1.67 16 22.80 ∧
    (max 0 (108 * (1 + 1.67) * (0.098 : ℝ) - 16 - 4.14 - 0.69 * 3.4)) ^ 2 ≤
      4 * 3.4 * (108 * (1 + 1.67) * 0.066 + 0.69 * (16 + 4.14)) ∧
    (22.80 : ℝ) + 1850 / 864 + 3.4 ≤ 40.225 - 9 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_4 h₀ h₁, wg_height_odd_4 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.066 =
        (325 * (0.40 - x) ^ 2 +
          40 * (x - 0.25) * (0.40 - x) +
          192 * (x - 0.25) ^ 2) / 3000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.069 - selfWGRho x =
        (75 * (0.40 - x) ^ 2 +
          760 * (x - 0.25) * (0.40 - x) +
          208 * (x - 0.25) ^ 2) / 3000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.098 - selfWGRho x =
        (11825 * (0.40 - x) ^ 2 +
          25480 * (x - 0.25) * (0.40 - x) +
          12224 * (x - 0.25) ^ 2) / 9000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.098 - (0.837 * selfWGRho x + 0.1 * x) =
        (6287125 * (0.40 - x) ^ 2 +
          8105960 * (x - 0.25) * (0.40 - x) +
          621088 * (x - 0.25) ^ 2) / 9000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
