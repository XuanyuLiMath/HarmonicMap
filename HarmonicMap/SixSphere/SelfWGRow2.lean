module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 2 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0.025, 0.10].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_2 {x : ℝ} (h₀ : 0.025 ≤ x) (h₁ : x ≤ 0.10) :
    selfWGHeight false x 0.50 9.5 14.12 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 9.5 - selfWGD false x =
        0.1 + (9992 * (0.10 - x) ^ 2 +
          21136 * (x - 0.025) * (0.10 - x) +
          11072 * (x - 0.025) ^ 2) / 45 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((14.12 - 9.5) * 9.5 - 44.88 * (1 - x)) =
        44 * (0.10 - x) / 25 + 1166 * (x - 0.025) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (9.5 - selfWGD false x) * (
          10 * ((14.12 - 9.5) * 9.5 - 44.88 * (1 - x)) -
          9.5 * (selfWGG false x - 1.63 * 9.5)) -
        9.5 * 0.50 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (306408265048 * (0.10 - x) ^ 5 +
          1359122301968 * (x - 0.025) * (0.10 - x) ^ 4 +
          2383973468128 * (x - 0.025) ^ 2 * (0.10 - x) ^ 3 +
          2062117963648 * (x - 0.025) ^ 3 * (0.10 - x) ^ 2 +
          876725201408 * (x - 0.025) ^ 4 * (0.10 - x) +
          145866188800 * (x - 0.025) ^ 5) / 1215 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_2 {x : ℝ} (h₀ : 0.025 ≤ x) (h₁ : x ≤ 0.10) :
    selfWGHeight true x 2 13 19.06 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 13 - selfWGD true x =
        0.1 + (12244 * (0.10 - x) ^ 2 +
          24812 * (x - 0.025) * (0.10 - x) +
          12544 * (x - 0.025) ^ 2) / 15 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((19.06 - 13) * 13 - 44.88 * (1 - x)) =
        11674 * (0.10 - x) / 25 + 12796 * (x - 0.025) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (13 - selfWGD true x) * (
          10 * ((19.06 - 13) * 13 - 44.88 * (1 - x)) -
          13 * (selfWGG true x - 1.63 * 13)) -
        13 * 2 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (22223319476384 * (0.10 - x) ^ 5 +
          90389853995680 * (x - 0.025) * (0.10 - x) ^ 4 +
          140461060629440 * (x - 0.025) ^ 2 * (0.10 - x) ^ 3 +
          101269720559360 * (x - 0.025) ^ 3 * (0.10 - x) ^ 2 +
          31598862008320 * (x - 0.025) ^ 4 * (0.10 - x) +
          2623664930816 * (x - 0.025) ^ 5) / 6075 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 2. -/
theorem self_wg_row_2 {x : ℝ} (h₀ : 0.025 ≤ x) (h₁ : x ≤ 0.10) :
    0.076 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.084 ∧ selfWGRho x ≤ 0.084 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.084 ∧
    selfWGHeight false x 0.50 9.5 14.12 ∧ selfWGHeight true x 2 13 19.06 ∧
    (max 0 (108 * (1 + 2) * (0.084 : ℝ) - 13 - 4.14 - 0.69 * 3.4)) ^ 2 ≤
      4 * 3.4 * (108 * (1 + 2) * 0.076 + 0.69 * (13 + 4.14)) ∧
    (19.06 : ℝ) + 3500 / 864 + 3.4 ≤ 40.225 - 12 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_2 h₀ h₁, wg_height_odd_2 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.076 =
        (11759 * (0.10 - x) ^ 2 +
          11272 * (x - 0.025) * (0.10 - x) +
          944 * (x - 0.025) ^ 2) / 9000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.084 - selfWGRho x =
        (347 * (0.10 - x) ^ 2 +
          4776 * (x - 0.025) * (0.10 - x) +
          3952 * (x - 0.025) ^ 2) / 3000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.084 - selfWGRho x =
        (347 * (0.10 - x) ^ 2 +
          4776 * (x - 0.025) * (0.10 - x) +
          3952 * (x - 0.025) ^ 2) / 3000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.084 - (0.837 * selfWGRho x + 0.1 * x) =
        (18778517 * (0.10 - x) ^ 2 +
          35806936 * (x - 0.025) * (0.10 - x) +
          15830672 * (x - 0.025) ^ 2) / 9000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
