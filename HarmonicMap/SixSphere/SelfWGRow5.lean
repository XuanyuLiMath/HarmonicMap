module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 5 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0.40, 0.50].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_5 {x : ℝ} (h₀ : 0.40 ≤ x) (h₁ : x ≤ 0.50) :
    selfWGHeight false x 0.60 11 15.55 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 11 - selfWGD false x =
        0.1 + (1622 * (0.50 - x) ^ 2 +
          3280 * (x - 0.40) * (0.50 - x) +
          1650 * (x - 0.40) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((15.55 - 11) * 11 - 44.88 * (1 - x)) =
        11561 * (0.50 - x) / 50 + 13805 * (x - 0.40) / 50 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (11 - selfWGD false x) * (
          10 * ((15.55 - 11) * 11 - 44.88 * (1 - x)) -
          11 * (selfWGG false x - 1.63 * 11)) -
        11 * 0.60 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (348704576 * (0.50 - x) ^ 5 +
          1700061088 * (x - 0.40) * (0.50 - x) ^ 4 +
          3371155040 * (x - 0.40) ^ 2 * (0.50 - x) ^ 3 +
          3400335840 * (x - 0.40) ^ 3 * (0.50 - x) ^ 2 +
          1743748600 * (x - 0.40) ^ 4 * (0.50 - x) +
          363209000 * (x - 0.40) ^ 5) / 5 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_5 {x : ℝ} (h₀ : 0.40 ≤ x) (h₁ : x ≤ 0.50) :
    selfWGHeight true x 1.67 16.5 23.40 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 16.5 - selfWGD true x =
        0.1 + (4237 * (0.50 - x) ^ 2 +
          8495 * (x - 0.40) * (0.50 - x) +
          4250 * (x - 0.40) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((23.40 - 16.5) * 16.5 - 44.88 * (1 - x)) =
        43461 * (0.50 - x) / 50 + 45705 * (x - 0.40) / 50 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (16.5 - selfWGD true x) * (
          10 * ((23.40 - 16.5) * 16.5 - 44.88 * (1 - x)) -
          16.5 * (selfWGG true x - 1.63 * 16.5)) -
        16.5 * 1.67 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (15538635882 * (0.50 - x) ^ 5 +
          65866340628 * (x - 0.40) * (0.50 - x) ^ 4 +
          109865430444 * (x - 0.40) ^ 2 * (0.50 - x) ^ 3 +
          89765589870 * (x - 0.40) ^ 3 * (0.50 - x) ^ 2 +
          35705968650 * (x - 0.40) ^ 4 * (0.50 - x) +
          5478090750 * (x - 0.40) ^ 5) / 25 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 5. -/
theorem self_wg_row_5 {x : ℝ} (h₀ : 0.40 ≤ x) (h₁ : x ≤ 0.50) :
    0.067 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.071 ∧ selfWGRho x ≤ 0.110 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.110 ∧
    selfWGHeight false x 0.60 11 15.55 ∧ selfWGHeight true x 1.67 16.5 23.40 ∧
    (max 0 (108 * (1 + 1.67) * (0.110 : ℝ) - 16.5 - 4.14 - 0.69 * 3.4)) ^ 2 ≤
      4 * 3.4 * (108 * (1 + 1.67) * 0.067 + 0.69 * (16.5 + 4.14)) ∧
    (23.40 : ℝ) + 1150 / 864 + 3.4 ≤ 40.225 - 9 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_5 h₀ h₁, wg_height_odd_5 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.067 =
        (44 * (0.50 - x) ^ 2 +
          260 * (x - 0.40) * (0.50 - x) +
          375 * (x - 0.40) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.071 - selfWGRho x =
        (356 * (0.50 - x) ^ 2 +
          540 * (x - 0.40) * (0.50 - x) +
          25 * (x - 0.40) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.110 - selfWGRho x =
        (4256 * (0.50 - x) ^ 2 +
          8340 * (x - 0.40) * (0.50 - x) +
          3925 * (x - 0.40) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.110 - (0.837 * selfWGRho x + 0.1 * x) =
        (1355272 * (0.50 - x) ^ 2 +
          1566580 * (x - 0.40) * (0.50 - x) +
          78225 * (x - 0.40) ^ 2) / 1000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
