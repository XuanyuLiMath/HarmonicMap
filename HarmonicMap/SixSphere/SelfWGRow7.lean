module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 7 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0.60, 0.65].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_7 {x : ℝ} (h₀ : 0.60 ≤ x) (h₁ : x ≤ 0.65) :
    selfWGHeight false x 0.60 11 15 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 11 - selfWGD false x =
        0.1 + (6648 * (0.65 - x) ^ 2 +
          13304 * (x - 0.60) * (0.65 - x) +
          6648 * (x - 0.60) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((15 - 11) * 11 - 44.88 * (1 - x)) =
        13024 * (0.65 - x) / 25 + 14146 * (x - 0.60) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (11 - selfWGD false x) * (
          10 * ((15 - 11) * 11 - 44.88 * (1 - x)) -
          11 * (selfWGG false x - 1.63 * 11)) -
        11 * 0.60 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (2492497920 * (0.65 - x) ^ 5 +
          15402793472 * (x - 0.60) * (0.65 - x) ^ 4 +
          37138610432 * (x - 0.60) ^ 2 * (0.65 - x) ^ 3 +
          43918707712 * (x - 0.60) ^ 3 * (0.65 - x) ^ 2 +
          25569863792 * (x - 0.60) ^ 4 * (0.65 - x) +
          5879468672 * (x - 0.60) ^ 5) / 5 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_7 {x : ℝ} (h₀ : 0.60 ≤ x) (h₁ : x ≤ 0.65) :
    selfWGHeight true x 1.67 16.8 23.82 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 16.8 - selfWGD true x =
        0.1 + (17588 * (0.65 - x) ^ 2 +
          35154 * (x - 0.60) * (0.65 - x) +
          17558 * (x - 0.60) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((23.82 - 16.8) * 16.8 - 44.88 * (1 - x)) =
        49992 * (0.65 - x) / 25 + 51114 * (x - 0.60) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (16.8 - selfWGD true x) * (
          10 * ((23.82 - 16.8) * 16.8 - 44.88 * (1 - x)) -
          16.8 * (selfWGG true x - 1.63 * 16.8)) -
        16.8 * 1.67 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (778209017856 * (0.65 - x) ^ 5 +
          3488905433088 * (x - 0.60) * (0.65 - x) ^ 4 +
          6241255466496 * (x - 0.60) ^ 2 * (0.65 - x) ^ 3 +
          5571853738944 * (x - 0.60) ^ 3 * (0.65 - x) ^ 2 +
          2484505094592 * (x - 0.60) ^ 4 * (0.65 - x) +
          443210337024 * (x - 0.60) ^ 5) / 125 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 7. -/
theorem self_wg_row_7 {x : ℝ} (h₀ : 0.60 ≤ x) (h₁ : x ≤ 0.65) :
    0.077 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.082 ∧ selfWGRho x ≤ 0.134 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.134 ∧
    selfWGHeight false x 0.60 11 15 ∧ selfWGHeight true x 1.67 16.8 23.82 ∧
    (max 0 (108 * (1 + 1.67) * (0.134 : ℝ) - 16.8 - 4.14 - 0.69 * 3.4)) ^ 2 ≤
      4 * 3.4 * (108 * (1 + 1.67) * 0.077 + 0.69 * (16.8 + 4.14)) ∧
    (23.82 : ℝ) + 2525 / 864 + 3.4 ≤ 40.225 - 8.5 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_7 h₀ h₁, wg_height_odd_7 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.077 =
        (96 * (0.65 - x) ^ 2 +
          1808 * (x - 0.60) * (0.65 - x) +
          1871 * (x - 0.60) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.082 - selfWGRho x =
        (1904 * (0.65 - x) ^ 2 +
          2192 * (x - 0.60) * (0.65 - x) +
          129 * (x - 0.60) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.134 - selfWGRho x =
        (22704 * (0.65 - x) ^ 2 +
          43792 * (x - 0.60) * (0.65 - x) +
          20929 * (x - 0.60) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.134 - (0.837 * selfWGRho x + 0.1 * x) =
        (3740048 * (0.65 - x) ^ 2 +
          4127504 * (x - 0.60) * (0.65 - x) +
          254373 * (x - 0.60) ^ 2) / 1000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
