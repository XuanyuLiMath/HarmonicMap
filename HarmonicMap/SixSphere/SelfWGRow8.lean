module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 8 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0.65, 0.70].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_8 {x : ℝ} (h₀ : 0.65 ≤ x) (h₁ : x ≤ 0.70) :
    selfWGHeight false x 0.60 11 14.87 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 11 - selfWGD false x =
        0.1 + (6648 * (0.70 - x) ^ 2 +
          13288 * (x - 0.65) * (0.70 - x) +
          6632 * (x - 0.65) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((14.87 - 11) * 11 - 44.88 * (1 - x)) =
        13431 * (0.70 - x) / 25 + 14553 * (x - 0.65) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (11 - selfWGD false x) * (
          10 * ((14.87 - 11) * 11 - 44.88 * (1 - x)) -
          11 * (selfWGG false x - 1.63 * 11)) -
        11 * 0.60 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (2745823872 * (0.70 - x) ^ 5 +
          17560259728 * (x - 0.65) * (0.70 - x) ^ 4 +
          43220400256 * (x - 0.65) ^ 2 * (0.70 - x) ^ 3 +
          51750897792 * (x - 0.65) ^ 3 * (0.70 - x) ^ 2 +
          30352098304 * (x - 0.65) ^ 4 * (0.70 - x) +
          7007162624 * (x - 0.65) ^ 5) / 5 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_8 {x : ℝ} (h₀ : 0.65 ≤ x) (h₁ : x ≤ 0.70) :
    selfWGHeight true x 1.67 16.8 23.92 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 16.8 - selfWGD true x =
        0.1 + (17558 * (0.70 - x) ^ 2 +
          35078 * (x - 0.65) * (0.70 - x) +
          17512 * (x - 0.65) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((23.92 - 16.8) * 16.8 - 44.88 * (1 - x)) =
        51954 * (0.70 - x) / 25 + 53076 * (x - 0.65) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (16.8 - selfWGD true x) * (
          10 * ((23.92 - 16.8) * 16.8 - 44.88 * (1 - x)) -
          16.8 * (selfWGG true x - 1.63 * 16.8)) -
        16.8 * 1.67 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (681877857024 * (0.70 - x) ^ 5 +
          3140425155648 * (x - 0.65) * (0.70 - x) ^ 4 +
          5808751263168 * (x - 0.65) ^ 2 * (0.70 - x) ^ 3 +
          5401859978880 * (x - 0.65) ^ 3 * (0.70 - x) ^ 2 +
          2529764529408 * (x - 0.65) ^ 4 * (0.70 - x) +
          478108445184 * (x - 0.65) ^ 5) / 125 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 8. -/
theorem self_wg_row_8 {x : ℝ} (h₀ : 0.65 ≤ x) (h₁ : x ≤ 0.70) :
    0.081 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.087 ∧ selfWGRho x ≤ 0.143 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.143 ∧
    selfWGHeight false x 0.60 11 14.87 ∧ selfWGHeight true x 1.67 16.8 23.92 ∧
    (max 0 (108 * (1 + 1.67) * (0.143 : ℝ) - 16.8 - 4.14 - 0.69 * 3.4)) ^ 2 ≤
      4 * 3.4 * (108 * (1 + 1.67) * 0.081 + 0.69 * (16.8 + 4.14)) ∧
    (23.92 : ℝ) + 3090 / 864 + 3.4 ≤ 40.225 - 8.5 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_8 h₀ h₁, wg_height_odd_8 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.081 =
        (271 * (0.70 - x) ^ 2 +
          2476 * (x - 0.65) * (0.70 - x) +
          2364 * (x - 0.65) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.087 - selfWGRho x =
        (2129 * (0.70 - x) ^ 2 +
          2324 * (x - 0.65) * (0.70 - x) +
          36 * (x - 0.65) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.143 - selfWGRho x =
        (24529 * (0.70 - x) ^ 2 +
          47124 * (x - 0.65) * (0.70 - x) +
          22436 * (x - 0.65) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.143 - (0.837 * selfWGRho x + 0.1 * x) =
        (3854373 * (0.70 - x) ^ 2 +
          4089988 * (x - 0.65) * (0.70 - x) +
          102532 * (x - 0.65) ^ 2) / 1000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
