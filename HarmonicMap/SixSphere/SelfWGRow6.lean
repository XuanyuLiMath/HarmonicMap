module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 6 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0.50, 0.60].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_6 {x : ℝ} (h₀ : 0.50 ≤ x) (h₁ : x ≤ 0.60) :
    selfWGHeight false x 0.60 11 15.34 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 11 - selfWGD false x =
        0.1 + (1650 * (0.60 - x) ^ 2 +
          3320 * (x - 0.50) * (0.60 - x) +
          1662 * (x - 0.50) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((15.34 - 11) * 11 - 44.88 * (1 - x)) =
        6325 * (0.60 - x) / 25 + 7447 * (x - 0.50) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (11 - selfWGD false x) * (
          10 * ((15.34 - 11) * 11 - 44.88 * (1 - x)) -
          11 * (selfWGG false x - 1.63 * 11)) -
        11 * 0.60 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (206129000 * (0.60 - x) ^ 5 +
          1101093400 * (x - 0.50) * (0.60 - x) ^ 4 +
          2401254240 * (x - 0.50) ^ 2 * (0.60 - x) ^ 3 +
          2657943200 * (x - 0.50) ^ 3 * (0.60 - x) ^ 2 +
          1485661408 * (x - 0.50) ^ 4 * (0.60 - x) +
          334005760 * (x - 0.50) ^ 5) / 5 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_6 {x : ℝ} (h₀ : 0.50 ≤ x) (h₁ : x ≤ 0.60) :
    selfWGHeight true x 1.67 16.8 23.82 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 16.8 - selfWGD true x =
        0.1 + (4400 * (0.60 - x) ^ 2 +
          8805 * (x - 0.50) * (0.60 - x) +
          4397 * (x - 0.50) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((23.82 - 16.8) * 16.8 - 44.88 * (1 - x)) =
        23874 * (0.60 - x) / 25 + 24996 * (x - 0.50) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (16.8 - selfWGD true x) * (
          10 * ((23.82 - 16.8) * 16.8 - 44.88 * (1 - x)) -
          16.8 * (selfWGG true x - 1.63 * 16.8)) -
        16.8 * 1.67 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (58054566000 * (0.60 - x) ^ 5 +
          247805347200 * (x - 0.50) * (0.60 - x) ^ 4 +
          419531716560 * (x - 0.50) ^ 2 * (0.60 - x) ^ 3 +
          352190721216 * (x - 0.50) ^ 3 * (0.60 - x) ^ 2 +
          146728887552 * (x - 0.50) ^ 4 * (0.60 - x) +
          24319031808 * (x - 0.50) ^ 5) / 125 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 6. -/
theorem self_wg_row_6 {x : ℝ} (h₀ : 0.50 ≤ x) (h₁ : x ≤ 0.60) :
    0.070 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.078 ∧ selfWGRho x ≤ 0.125 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.125 ∧
    selfWGHeight false x 0.60 11 15.34 ∧ selfWGHeight true x 1.67 16.8 23.82 ∧
    (max 0 (108 * (1 + 1.67) * (0.125 : ℝ) - 16.8 - 4.14 - 0.69 * 3.4)) ^ 2 ≤
      4 * 3.4 * (108 * (1 + 1.67) * 0.070 + 0.69 * (16.8 + 4.14)) ∧
    (23.82 : ℝ) + 2000 / 864 + 3.4 ≤ 40.225 - 8.5 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_6 h₀ h₁, wg_height_odd_6 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.070 =
        (75 * (0.60 - x) ^ 2 +
          640 * (x - 0.50) * (0.60 - x) +
          724 * (x - 0.50) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.078 - selfWGRho x =
        (725 * (0.60 - x) ^ 2 +
          960 * (x - 0.50) * (0.60 - x) +
          76 * (x - 0.50) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.125 - selfWGRho x =
        (5425 * (0.60 - x) ^ 2 +
          10360 * (x - 0.50) * (0.60 - x) +
          4776 * (x - 0.50) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.125 - (0.837 * selfWGRho x + 0.1 * x) =
        (1578225 * (0.60 - x) ^ 2 +
          1746320 * (x - 0.50) * (0.60 - x) +
          35012 * (x - 0.50) ^ 2) / 1000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
