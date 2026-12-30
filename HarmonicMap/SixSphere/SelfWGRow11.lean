module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 11 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0.80, 0.85].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_11 {x : ℝ} (h₀ : 0.80 ≤ x) (h₁ : x ≤ 0.85) :
    selfWGHeight false x 0.75 12 15.48 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 12 - selfWGD false x =
        0.1 + (8552 * (0.85 - x) ^ 2 +
          17048 * (x - 0.80) * (0.85 - x) +
          8488 * (x - 0.80) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((15.48 - 12) * 12 - 44.88 * (1 - x)) =
        16392 * (0.85 - x) / 25 + 17514 * (x - 0.80) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (12 - selfWGD false x) * (
          10 * ((15.48 - 12) * 12 - 44.88 * (1 - x)) -
          12 * (selfWGG false x - 1.63 * 12)) -
        12 * 0.75 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (3815018496 * (0.85 - x) ^ 5 +
          27302254848 * (x - 0.80) * (0.85 - x) ^ 4 +
          71652831744 * (x - 0.80) ^ 2 * (0.85 - x) ^ 3 +
          89281763712 * (x - 0.80) ^ 3 * (0.85 - x) ^ 2 +
          53738467776 * (x - 0.80) ^ 4 * (0.85 - x) +
          12622296960 * (x - 0.80) ^ 5) / 5 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_11 {x : ℝ} (h₀ : 0.80 ≤ x) (h₁ : x ≤ 0.85) :
    selfWGHeight true x 1.34 15.5 21.14 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 15.5 - selfWGD true x =
        0.1 + (14772 * (0.85 - x) ^ 2 +
          29458 * (x - 0.80) * (0.85 - x) +
          14678 * (x - 0.80) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((21.14 - 15.5) * 15.5 - 44.88 * (1 - x)) =
        39222 * (0.85 - x) / 25 + 40344 * (x - 0.80) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (15.5 - selfWGD true x) * (
          10 * ((21.14 - 15.5) * 15.5 - 44.88 * (1 - x)) -
          15.5 * (selfWGG true x - 1.63 * 15.5)) -
        15.5 * 1.34 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (60728449856 * (0.85 - x) ^ 5 +
          335269973696 * (x - 0.80) * (0.85 - x) ^ 4 +
          741661542400 * (x - 0.80) ^ 2 * (0.85 - x) ^ 3 +
          820537718216 * (x - 0.80) ^ 3 * (0.85 - x) ^ 2 +
          453525866856 * (x - 0.80) ^ 4 * (0.85 - x) +
          100108154304 * (x - 0.80) ^ 5) / 25 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 11. -/
theorem self_wg_row_11 {x : ℝ} (h₀ : 0.80 ≤ x) (h₁ : x ≤ 0.85) :
    0.099 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.108 ∧ selfWGRho x ≤ 0.176 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.176 ∧
    selfWGHeight false x 0.75 12 15.48 ∧ selfWGHeight true x 1.34 15.5 21.14 ∧
    (max 0 (108 * (1 + 1.34) * (0.176 : ℝ) - 15.5 - 4.14 - 0.69 * 3.4)) ^ 2 ≤
      4 * 3.4 * (108 * (1 + 1.34) * 0.099 + 0.69 * (15.5 + 4.14)) ∧
    (21.14 : ℝ) + 4950 / 864 + 3.4 ≤ 40.225 - 8.5 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_11 h₀ h₁, wg_height_odd_11 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.099 =
        (304 * (0.85 - x) ^ 2 +
          3496 * (x - 0.80) * (0.85 - x) +
          3351 * (x - 0.80) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.108 - selfWGRho x =
        (3296 * (0.85 - x) ^ 2 +
          3704 * (x - 0.80) * (0.85 - x) +
          249 * (x - 0.80) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.176 - selfWGRho x =
        (30496 * (0.85 - x) ^ 2 +
          58104 * (x - 0.80) * (0.85 - x) +
          27449 * (x - 0.80) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.176 - (0.837 * selfWGRho x + 0.1 * x) =
        (5000352 * (0.85 - x) ^ 2 +
          5583448 * (x - 0.80) * (0.85 - x) +
          450013 * (x - 0.80) ^ 2) / 1000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
