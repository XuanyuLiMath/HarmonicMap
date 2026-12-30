module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 1 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0, 0.025].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_1 {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 0.025) :
    selfWGHeight false x 0.50 8.5 13.79 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 8.5 - selfWGD false x =
        0.1 + (1600 * (0.025 - x) ^ 2 +
          3600 * (x - 0) * (0.025 - x) +
          1992 * (x - 0) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((13.79 - 8.5) * 8.5 - 44.88 * (1 - x)) =
        85 * (0.025 - x) / 25 + 1207 * (x - 0) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (8.5 - selfWGD false x) * (
          10 * ((13.79 - 8.5) * 8.5 - 44.88 * (1 - x)) -
          8.5 * (selfWGG false x - 1.63 * 8.5)) -
        8.5 * 0.50 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (72878592000 * (0.025 - x) ^ 5 +
          317678592000 * (x - 0) * (0.025 - x) ^ 4 +
          542619349760 * (x - 0) ^ 2 * (0.025 - x) ^ 3 +
          450598026080 * (x - 0) ^ 3 * (0.025 - x) ^ 2 +
          179658997712 * (x - 0) ^ 4 * (0.025 - x) +
          26880319624 * (x - 0) ^ 5) / 5 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_1 {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 0.025) :
    selfWGHeight true x 2 12 15.75 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 12 - selfWGD true x =
        0.1 + (28400 * (0.025 - x) ^ 2 +
          57140 * (x - 0) * (0.025 - x) +
          28732 * (x - 0) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((15.75 - 12) * 12 - 44.88 * (1 - x)) =
        120 * (0.025 - x) / 25 + 1242 * (x - 0) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (12 - selfWGD true x) * (
          10 * ((15.75 - 12) * 12 - 44.88 * (1 - x)) -
          12 * (selfWGG true x - 1.63 * 12)) -
        12 * 2 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (8817745920000 * (0.025 - x) ^ 5 +
          37442686464000 * (x - 0) * (0.025 - x) ^ 4 +
          61711372339200 * (x - 0) ^ 2 * (0.025 - x) ^ 3 +
          48655190841600 * (x - 0) ^ 3 * (0.025 - x) ^ 2 +
          17858278512000 * (x - 0) ^ 4 * (0.025 - x) +
          2289519455616 * (x - 0) ^ 5) / 25 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 1. -/
theorem self_wg_row_1 {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 0.025) :
    0.083 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.086 ∧ selfWGRho x ≤ 0.086 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.086 ∧
    selfWGHeight false x 0.50 8.5 13.79 ∧ selfWGHeight true x 2 12 15.75 ∧
    (max 0 (108 * (1 + 2) * (0.086 : ℝ) - 12 - 4.14 - 0.69 * 3.4)) ^ 2 ≤
      4 * 3.4 * (108 * (1 + 2) * 0.083 + 0.69 * (12 + 4.14)) ∧
    (15.75 : ℝ) + 3844 / 864 + 3.4 ≤ 40.225 - 12 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_1 h₀ h₁, wg_height_odd_1 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.083 =
        (4800 * (0.025 - x) ^ 2 +
          5200 * (x - 0) * (0.025 - x) +
          559 * (x - 0) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.086 - selfWGRho x =
        (4400 * (x - 0) * (0.025 - x) +
          4241 * (x - 0) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.086 - selfWGRho x =
        (4400 * (x - 0) * (0.025 - x) +
          4241 * (x - 0) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.086 - (0.837 * selfWGRho x + 0.1 * x) =
        (22428800 * (0.025 - x) ^ 2 +
          44540400 * (x - 0) * (0.025 - x) +
          21978517 * (x - 0) ^ 2) / 1000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
