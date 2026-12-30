module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 13 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0.90, 1].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_13 {x : ℝ} (h₀ : 0.90 ≤ x) (h₁ : x ≤ 1) :
    selfWGHeight false x 1.10 13.8 17.98 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 13.8 - selfWGD false x =
        0.1 + (3002 * (1 - x) ^ 2 +
          5960 * (x - 0.90) * (1 - x) +
          2950 * (x - 0.90) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((17.98 - 13.8) * 13.8 - 44.88 * (1 - x)) =
        13299 * (1 - x) / 25 + 14421 * (x - 0.90) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (13.8 - selfWGD false x) * (
          10 * ((17.98 - 13.8) * 13.8 - 44.88 * (1 - x)) -
          13.8 * (selfWGG false x - 1.63 * 13.8)) -
        13.8 * 1.10 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (1738321752 * (1 - x) ^ 5 +
          13526159016 * (x - 0.90) * (1 - x) ^ 4 +
          37397442384 * (x - 0.90) ^ 2 * (1 - x) ^ 3 +
          48390525408 * (x - 0.90) ^ 3 * (1 - x) ^ 2 +
          30000266640 * (x - 0.90) ^ 4 * (1 - x) +
          7219332000 * (x - 0.90) ^ 5) / 25 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_13 {x : ℝ} (h₀ : 0.90 ≤ x) (h₁ : x ≤ 1) :
    selfWGHeight true x 0.91 13 17.20 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 13 - selfWGD true x =
        0.1 + (2392 * (1 - x) ^ 2 +
          4725 * (x - 0.90) * (1 - x) +
          2325 * (x - 0.90) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((17.20 - 13) * 13 - 44.88 * (1 - x)) =
        12528 * (1 - x) / 25 + 13650 * (x - 0.90) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (13 - selfWGD true x) * (
          10 * ((17.20 - 13) * 13 - 44.88 * (1 - x)) -
          13 * (selfWGG true x - 1.63 * 13)) -
        13 * 0.91 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (1097051388 * (1 - x) ^ 5 +
          8066665624 * (x - 0.90) * (1 - x) ^ 4 +
          21664004132 * (x - 0.90) ^ 2 * (1 - x) ^ 3 +
          27539892080 * (x - 0.90) ^ 3 * (1 - x) ^ 2 +
          16868038000 * (x - 0.90) ^ 4 * (1 - x) +
          4022525000 * (x - 0.90) ^ 5) / 25 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 13. -/
theorem self_wg_row_13 {x : ℝ} (h₀ : 0.90 ≤ x) (h₁ : x ≤ 1) :
    0.115 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.135 ∧ selfWGRho x ≤ 0.214 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.214 ∧
    selfWGHeight false x 1.10 13.8 17.98 ∧ selfWGHeight true x 0.91 13 17.20 ∧
    (max 0 (108 * (1 + 0.91) * (0.214 : ℝ) - 13 - 4.14 - 0.69 * 4.9)) ^ 2 ≤
      4 * 4.9 * (108 * (1 + 0.91) * 0.115 + 0.69 * (13 + 4.14)) ∧
    (17.20 : ℝ) + 7090 / 864 + 4.9 ≤ 40.225 - 8.5 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_13 h₀ h₁, wg_height_odd_13 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.115 =
        (79 * (1 - x) ^ 2 +
          1920 * (x - 0.90) * (1 - x) +
          2000 * (x - 0.90) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.135 - selfWGRho x =
        (1921 * (1 - x) ^ 2 +
          2080 * (x - 0.90) * (1 - x)) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.214 - selfWGRho x =
        (9821 * (1 - x) ^ 2 +
          17880 * (x - 0.90) * (1 - x) +
          7900 * (x - 0.90) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.214 - (0.837 * selfWGRho x + 0.1 * x) =
        (2708377 * (1 - x) ^ 2 +
          2941960 * (x - 0.90) * (1 - x) +
          100500 * (x - 0.90) ^ 2) / 1000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
