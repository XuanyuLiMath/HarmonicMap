module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 3 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0.10, 0.25].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_3 {x : ℝ} (h₀ : 0.10 ≤ x) (h₁ : x ≤ 0.25) :
    selfWGHeight false x 0.60 10.5 15.53 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 10.5 - selfWGD false x =
        0.1 + (4768 * (0.25 - x) ^ 2 +
          10040 * (x - 0.10) * (0.25 - x) +
          5200 * (x - 0.10) ^ 2) / 45 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((15.53 - 10.5) * 10.5 - 44.88 * (1 - x)) =
        4141 * (0.25 - x) / 50 + 6385 * (x - 0.10) / 50 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (10.5 - selfWGD false x) * (
          10 * ((15.53 - 10.5) * 10.5 - 44.88 * (1 - x)) -
          10.5 * (selfWGG false x - 1.63 * 10.5)) -
        10.5 * 0.60 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (988647360 * (0.25 - x) ^ 5 +
          4375003744 * (x - 0.10) * (0.25 - x) ^ 4 +
          7719958800 * (x - 0.10) ^ 2 * (0.25 - x) ^ 3 +
          6803959560 * (x - 0.10) ^ 3 * (0.25 - x) ^ 2 +
          3003989800 * (x - 0.10) ^ 4 * (0.25 - x) +
          533613000 * (x - 0.10) ^ 5) / 45 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_3 {x : ℝ} (h₀ : 0.10 ≤ x) (h₁ : x ≤ 0.25) :
    selfWGHeight true x 1.67 15 21.06 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 15 - selfWGD true x =
        0.1 + (13408 * (0.25 - x) ^ 2 +
          27230 * (x - 0.10) * (0.25 - x) +
          13750 * (x - 0.10) ^ 2) / 45 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((21.06 - 15) * 15 - 44.88 * (1 - x)) =
        8418 * (0.25 - x) / 25 + 9540 * (x - 0.10) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (15 - selfWGD true x) * (
          10 * ((21.06 - 15) * 15 - 44.88 * (1 - x)) -
          15 * (selfWGG true x - 1.63 * 15)) -
        15 * 1.67 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (7823721856 * (0.25 - x) ^ 5 +
          31901326784 * (x - 0.10) * (0.25 - x) ^ 4 +
          50264004192 * (x - 0.10) ^ 2 * (0.25 - x) ^ 3 +
          37614708400 * (x - 0.10) ^ 3 * (0.25 - x) ^ 2 +
          12923123600 * (x - 0.10) ^ 4 * (0.25 - x) +
          1494792000 * (x - 0.10) ^ 5) / 45 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 3. -/
theorem self_wg_row_3 {x : ℝ} (h₀ : 0.10 ≤ x) (h₁ : x ≤ 0.25) :
    0.068 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.077 ∧ selfWGRho x ≤ 0.083 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.083 ∧
    selfWGHeight false x 0.60 10.5 15.53 ∧ selfWGHeight true x 1.67 15 21.06 ∧
    (max 0 (108 * (1 + 1.67) * (0.083 : ℝ) - 15 - 4.14 - 0.69 * 3.4)) ^ 2 ≤
      4 * 3.4 * (108 * (1 + 1.67) * 0.068 + 0.69 * (15 + 4.14)) ∧
    (21.06 : ℝ) + 1850 / 864 + 3.4 ≤ 40.225 - 9 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_3 h₀ h₁, wg_height_odd_3 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.068 =
        (3436 * (0.25 - x) ^ 2 +
          2180 * (x - 0.10) * (0.25 - x) +
          175 * (x - 0.10) ^ 2) / 9000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.077 - selfWGRho x =
        (164 * (0.25 - x) ^ 2 +
          5020 * (x - 0.10) * (0.25 - x) +
          3425 * (x - 0.10) ^ 2) / 9000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.083 - selfWGRho x =
        (2564 * (0.25 - x) ^ 2 +
          9820 * (x - 0.10) * (0.25 - x) +
          5825 * (x - 0.10) ^ 2) / 9000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.083 - (0.837 * selfWGRho x + 0.1 * x) =
        (3557668 * (0.25 - x) ^ 2 +
          5042540 * (x - 0.10) * (0.25 - x) +
          287125 * (x - 0.10) ^ 2) / 9000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
