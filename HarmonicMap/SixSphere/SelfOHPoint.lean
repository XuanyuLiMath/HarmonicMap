module

public import HarmonicMap.SixSphere.SelfOHZero
public import HarmonicMap.SixSphere.SelfOHThree
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Interpolation of the two trace estimates

III.5E.3 of `main.tex`. Beyond the second endpoint the
remaining increment is nonnegative on the orthogonal residual.
-/

public section

namespace HarmonicMap

private theorem oh_square {L J R : ℝ} (hl : 0 < L) (hd : 0 ≤ L * J - R ^ 2) (x y : ℝ) :
    0 ≤ L * x ^ 2 + 2 * x * R * y + J * y ^ 2 := by
  apply le_of_mul_le_mul_left _ hl
  linear_combination sq_nonneg (L * x + R * y) + y ^ 2 * hd

/-- The mixed term is paid by the interpolated trace price, including for g above three. -/
theorem self_oh_point {g r : ℝ} (hg : 0 ≤ g) (hr : 0 ≤ r) (hr' : r ≤ 1) (x y : ℝ) :
    let h := min g 3
    let q := 0.018 + 0.013 * h
    let m := 5.3 - 0.6 * h
    let L := (1 - h / 3) * selfOHZero r + h / 3 * selfOHThree r
    0 ≤ L * x ^ 2 + 2 * x * selfOHR q m r * y + selfOHJ g q r * y ^ 2 := by
  intro h q m L
  have hs : r ^ 2 ≤ 1 := pow_le_one₀ hr hr'
  have hl : 0 < selfOHZero r := by
    have : 0 ≤ 160 - 100 * r ^ 2 := by linarith only [hs]
    unfold selfOHZero
    positivity
  have hl' : 0 < selfOHThree r := by
    have : 0 ≤ 240 - 140 * r ^ 2 := by linarith only [hs]
    unfold selfOHThree
    positivity
  have h₀ := oh_square hl (le_trans (by norm_num : (0 : ℝ) ≤ 11) (self_oh_zero hr hr')) x y
  have h₃ := oh_square hl' (le_trans (by norm_num : (0 : ℝ) ≤ 68) (self_oh_three hr hr')) x y
  have hh : 0 ≤ h := le_min hg (by norm_num)
  have hp : 0 ≤ 1 - h / 3 := by linarith only [show h ≤ 3 from min_le_right _ _]
  have he : 0 ≤ g - h := sub_nonneg.mpr (min_le_left _ _)
  unfold L q m
  unfold selfOHR selfOHJ at h₀ h₃ ⊢
  linear_combination (1 - h / 3) * h₀ + (h / 3) * h₃ + 13.48 * y ^ 2 * he

end HarmonicMap
