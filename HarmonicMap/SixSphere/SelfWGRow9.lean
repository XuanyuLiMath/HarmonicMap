module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 9 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0.70, 0.75].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_9 {x : ℝ} (h₀ : 0.70 ≤ x) (h₁ : x ≤ 0.75) :
    selfWGHeight false x 0.60 11.1 14.67 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 11.1 - selfWGD false x =
        0.1 + (6832 * (0.75 - x) ^ 2 +
          13640 * (x - 0.70) * (0.75 - x) +
          6800 * (x - 0.70) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((14.67 - 11.1) * 11.1 - 44.88 * (1 - x)) =
        26163 * (0.75 - x) / 50 + 28407 * (x - 0.70) / 50 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (11.1 - selfWGD false x) * (
          10 * ((14.67 - 11.1) * 11.1 - 44.88 * (1 - x)) -
          11.1 * (selfWGG false x - 1.63 * 11.1)) -
        11.1 * 0.60 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (10268918208 * (0.75 - x) ^ 5 +
          75787968096 * (x - 0.70) * (0.75 - x) ^ 4 +
          202644751248 * (x - 0.70) ^ 2 * (0.75 - x) ^ 3 +
          255852430536 * (x - 0.70) ^ 3 * (0.75 - x) ^ 2 +
          155575731720 * (x - 0.70) ^ 4 * (0.75 - x) +
          36848991000 * (x - 0.70) ^ 5) / 25 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_9 {x : ℝ} (h₀ : 0.70 ≤ x) (h₁ : x ≤ 0.75) :
    selfWGHeight true x 1.67 16.7 23.95 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 16.7 - selfWGD true x =
        0.1 + (17312 * (0.75 - x) ^ 2 +
          34570 * (x - 0.70) * (0.75 - x) +
          17250 * (x - 0.70) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((23.95 - 16.7) * 16.7 - 44.88 * (1 - x)) =
        107611 * (0.75 - x) / 50 + 109855 * (x - 0.70) / 50 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (16.7 - selfWGD true x) * (
          10 * ((23.95 - 16.7) * 16.7 - 44.88 * (1 - x)) -
          16.7 * (selfWGG true x - 1.63 * 16.7)) -
        16.7 * 1.67 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (546349583936 * (0.75 - x) ^ 5 +
          2590903784128 * (x - 0.70) * (0.75 - x) ^ 4 +
          4963183733264 * (x - 0.70) ^ 2 * (0.75 - x) ^ 3 +
          4806951703800 * (x - 0.70) ^ 3 * (0.75 - x) ^ 2 +
          2356206178200 * (x - 0.70) ^ 4 * (0.75 - x) +
          467883938000 * (x - 0.70) ^ 5) / 125 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 9. -/
theorem self_wg_row_9 {x : ℝ} (h₀ : 0.70 ≤ x) (h₁ : x ≤ 0.75) :
    0.086 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.093 ∧ selfWGRho x ≤ 0.153 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.153 ∧
    selfWGHeight false x 0.60 11.1 14.67 ∧ selfWGHeight true x 1.67 16.7 23.95 ∧
    (max 0 (108 * (1 + 1.67) * (0.153 : ℝ) - 16.7 - 4.14 - 0.69 * 3.4)) ^ 2 ≤
      4 * 3.4 * (108 * (1 + 1.67) * 0.086 + 0.69 * (16.7 + 4.14)) ∧
    (23.95 : ℝ) + 3690 / 864 + 3.4 ≤ 40.225 - 8.5 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_9 h₀ h₁, wg_height_odd_9 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.086 =
        (364 * (0.75 - x) ^ 2 +
          2980 * (x - 0.70) * (0.75 - x) +
          2775 * (x - 0.70) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.093 - selfWGRho x =
        (2436 * (0.75 - x) ^ 2 +
          2620 * (x - 0.70) * (0.75 - x) +
          25 * (x - 0.70) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.153 - selfWGRho x =
        (26436 * (0.75 - x) ^ 2 +
          50620 * (x - 0.70) * (0.75 - x) +
          24025 * (x - 0.70) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.153 - (0.837 * selfWGRho x + 0.1 * x) =
        (4102532 * (0.75 - x) ^ 2 +
          4320140 * (x - 0.70) * (0.75 - x) +
          84525 * (x - 0.70) ^ 2) / 1000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
