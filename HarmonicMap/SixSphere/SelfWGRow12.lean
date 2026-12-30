module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 12 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0.85, 0.90].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_12 {x : ℝ} (h₀ : 0.85 ≤ x) (h₁ : x ≤ 0.90) :
    selfWGHeight false x 0.85 12.5 16.05 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 12.5 - selfWGD false x =
        0.1 + (9488 * (0.90 - x) ^ 2 +
          18904 * (x - 0.85) * (0.90 - x) +
          9408 * (x - 0.85) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((16.05 - 12.5) * 12.5 - 44.88 * (1 - x)) =
        37643 * (0.90 - x) / 50 + 39887 * (x - 0.85) / 50 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (12.5 - selfWGD false x) * (
          10 * ((16.05 - 12.5) * 12.5 - 44.88 * (1 - x)) -
          12.5 * (selfWGG false x - 1.63 * 12.5)) -
        12.5 * 0.85 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (880580376 * (0.90 - x) ^ 5 +
          6501943224 * (x - 0.85) * (0.90 - x) ^ 4 +
          17341691928 * (x - 0.85) ^ 2 * (0.90 - x) ^ 3 +
          21815924592 * (x - 0.85) ^ 3 * (0.90 - x) ^ 2 +
          13211539456 * (x - 0.85) ^ 4 * (0.90 - x) +
          3115943424 * (x - 0.85) ^ 5) / 1 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_12 {x : ℝ} (h₀ : 0.85 ≤ x) (h₁ : x ≤ 0.90) :
    selfWGHeight true x 1.18 14.5 19.66 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 14.5 - selfWGD true x =
        0.1 + (12678 * (0.90 - x) ^ 2 +
          25254 * (x - 0.85) * (0.90 - x) +
          12568 * (x - 0.85) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((19.66 - 14.5) * 14.5 - 44.88 * (1 - x)) =
        34044 * (0.90 - x) / 25 + 35166 * (x - 0.85) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (14.5 - selfWGD true x) * (
          10 * ((19.66 - 14.5) * 14.5 - 44.88 * (1 - x)) -
          14.5 * (selfWGG true x - 1.63 * 14.5)) -
        14.5 * 1.18 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (47500127488 * (0.90 - x) ^ 5 +
          279927693704 * (x - 0.85) * (0.90 - x) ^ 4 +
          650301946648 * (x - 0.85) ^ 2 * (0.90 - x) ^ 3 +
          746236878352 * (x - 0.85) ^ 3 * (0.90 - x) ^ 2 +
          423775572896 * (x - 0.85) ^ 4 * (0.90 - x) +
          95413062912 * (x - 0.85) ^ 5) / 25 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 12. -/
theorem self_wg_row_12 {x : ℝ} (h₀ : 0.85 ≤ x) (h₁ : x ≤ 0.90) :
    0.107 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.116 ∧ selfWGRho x ≤ 0.188 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.188 ∧
    selfWGHeight false x 0.85 12.5 16.05 ∧ selfWGHeight true x 1.18 14.5 19.66 ∧
    (max 0 (108 * (1 + 1.18) * (0.188 : ℝ) - 14.5 - 4.14 - 0.69 * 4.9)) ^ 2 ≤
      4 * 4.9 * (108 * (1 + 1.18) * 0.107 + 0.69 * (14.5 + 4.14)) ∧
    (19.66 : ℝ) + 5620 / 864 + 4.9 ≤ 40.225 - 8.5 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_12 h₀ h₁, wg_height_odd_12 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.107 =
        (151 * (0.90 - x) ^ 2 +
          3508 * (x - 0.85) * (0.90 - x) +
          3516 * (x - 0.85) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.116 - selfWGRho x =
        (3449 * (0.90 - x) ^ 2 +
          3692 * (x - 0.85) * (0.90 - x) +
          84 * (x - 0.85) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.188 - selfWGRho x =
        (32249 * (0.90 - x) ^ 2 +
          61292 * (x - 0.85) * (0.90 - x) +
          28884 * (x - 0.85) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.188 - (0.837 * selfWGRho x + 0.1 * x) =
        (5250013 * (0.90 - x) ^ 2 +
          5816604 * (x - 0.85) * (0.90 - x) +
          433508 * (x - 0.85) ^ 2) / 1000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
