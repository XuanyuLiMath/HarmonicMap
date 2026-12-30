module

public import HarmonicMap.Defs.SelfWG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interval 10 of the two degree-one comparisons

III.4G.2 of `main.tex`. The polynomial differences in (WH14) and
(WH16) have nonnegative Bernstein coefficients on [0.75, 0.80].
The determinant uses the varying squared mixed coefficient.
-/

public section

namespace HarmonicMap

private theorem wg_height_even_10 {x : ℝ} (h₀ : 0.75 ≤ x) (h₁ : x ≤ 0.80) :
    selfWGHeight false x 0.65 11.4 14.88 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 11.4 - selfWGD false x =
        0.1 + (7400 * (0.80 - x) ^ 2 +
          14760 * (x - 0.75) * (0.80 - x) +
          7352 * (x - 0.75) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((14.88 - 11.4) * 11.4 - 44.88 * (1 - x)) =
        14226 * (0.80 - x) / 25 + 15348 * (x - 0.75) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (11.4 - selfWGD false x) * (
          10 * ((14.88 - 11.4) * 11.4 - 44.88 * (1 - x)) -
          11.4 * (selfWGG false x - 1.63 * 11.4)) -
        11.4 * 0.65 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (14058616800 * (0.80 - x) ^ 5 +
          101201387280 * (x - 0.75) * (0.80 - x) ^ 4 +
          266613734976 * (x - 0.75) ^ 2 * (0.80 - x) ^ 3 +
          333165547008 * (x - 0.75) ^ 3 * (0.80 - x) ^ 2 +
          201000079680 * (x - 0.75) ^ 4 * (0.80 - x) +
          47305485312 * (x - 0.75) ^ 5) / 25 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

private theorem wg_height_odd_10 {x : ℝ} (h₀ : 0.75 ≤ x) (h₁ : x ≤ 0.80) :
    selfWGHeight true x 1.54 16.2 22.88 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_⟩
  · have he : 16.2 - selfWGD true x =
        0.1 + (16250 * (0.80 - x) ^ 2 +
          32430 * (x - 0.75) * (0.80 - x) +
          16172 * (x - 0.75) ^ 2) / 5 := by
      unfold selfWGD
      simp
      ring
    rw [he]
    positivity
  · have he : ((22.88 - 16.2) * 16.2 - 44.88 * (1 - x)) =
        48498 * (0.80 - x) / 25 + 49620 * (x - 0.75) / 25 := by ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 4 * (16.2 - selfWGD true x) * (
          10 * ((22.88 - 16.2) * 16.2 - 44.88 * (1 - x)) -
          16.2 * (selfWGG true x - 1.63 * 16.2)) -
        16.2 * 1.54 ^ 2 * x * (46 - 16 * x) ^ 2 =
        (441261996000 * (0.80 - x) ^ 5 +
          2230556890800 * (x - 0.75) * (0.80 - x) ^ 4 +
          4561776151440 * (x - 0.75) ^ 2 * (0.80 - x) ^ 3 +
          4713976311744 * (x - 0.75) ^ 3 * (0.80 - x) ^ 2 +
          2458528565568 * (x - 0.75) ^ 4 * (0.80 - x) +
          517033443072 * (x - 0.75) ^ 5) / 125 := by
      unfold selfWGD selfWGG
      simp
      ring
    rw [he]
    positivity

/-- The two polynomial bounds, two heights and odd discriminant on interval 10. -/
theorem self_wg_row_10 {x : ℝ} (h₀ : 0.75 ≤ x) (h₁ : x ≤ 0.80) :
    0.092 ≤ selfWGRho x ∧ selfWGRho x ≤ 0.100 ∧ selfWGRho x ≤ 0.164 ∧
    0.837 * selfWGRho x + 0.1 * x ≤ 0.164 ∧
    selfWGHeight false x 0.65 11.4 14.88 ∧ selfWGHeight true x 1.54 16.2 22.88 ∧
    (max 0 (108 * (1 + 1.54) * (0.164 : ℝ) - 16.2 - 4.14 - 0.69 * 3.4)) ^ 2 ≤
      4 * 3.4 * (108 * (1 + 1.54) * 0.092 + 0.69 * (16.2 + 4.14)) ∧
    (22.88 : ℝ) + 4310 / 864 + 3.4 ≤ 40.225 - 8.5 := by
  have ha := sub_nonneg.mpr h₀
  have hb := sub_nonneg.mpr h₁
  refine ⟨?_, ?_, ?_, ?_, wg_height_even_10 h₀ h₁, wg_height_odd_10 h₀ h₁, ?_, ?_⟩
  · apply sub_nonneg.mp
    have he : selfWGRho x - 0.092 =
        (375 * (0.80 - x) ^ 2 +
          3320 * (x - 0.75) * (0.80 - x) +
          3104 * (x - 0.75) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.100 - selfWGRho x =
        (2825 * (0.80 - x) ^ 2 +
          3080 * (x - 0.75) * (0.80 - x) +
          96 * (x - 0.75) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.164 - selfWGRho x =
        (28425 * (0.80 - x) ^ 2 +
          54280 * (x - 0.75) * (0.80 - x) +
          25696 * (x - 0.75) ^ 2) / 1000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · apply sub_nonneg.mp
    have he : 0.164 - (0.837 * selfWGRho x + 0.1 * x) =
        (4484525 * (0.80 - x) ^ 2 +
          4817960 * (x - 0.75) * (0.80 - x) +
          200352 * (x - 0.75) ^ 2) / 1000000 := by
      unfold selfWGRho
      ring
    rw [he]
    positivity
  · norm_num [max_def]
  · norm_num

end HarmonicMap
