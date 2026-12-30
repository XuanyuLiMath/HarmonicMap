module

public import HarmonicMap.SixSphere.SelfFEPivot
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Nine lower bounds on degree six

III.5C.2 of `main.tex`. Check the signed recurrence on the six rows
starting at degree eight. At all but the first knot the last
three rows are nonnegative.
-/

public section

namespace HarmonicMap

private theorem fe_nonneg {d : ℝ} (hd : 0.02 ≤ d) (f : ℕ → ℝ) {j : ℕ} (hj : 14 ≤ j) :
    0 ≤ selfFERow d f j := by
  have h : (14 : ℝ) ≤ j := by exact_mod_cast hj
  have he : (266 : ℝ) ≤ (j : ℝ) * (j + 5) := by
    linarith only [h, sq_nonneg ((j : ℝ) - 14)]
  have hw : 0 ≤ selfFEWeight j := by
    unfold selfFEWeight
    linarith only [h, sq_nonneg ((j : ℝ) - 14)]
  refine add_nonneg (mul_nonneg hw (sq_nonneg _)) (mul_nonneg ?_ (sq_nonneg _))
  linarith only [he, mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ (j : ℝ) * (j + 5))]

private theorem fe_rows_nonneg {d : ℝ} (hd : 0.02 ≤ d) (f : ℕ → ℝ) :
    0 ≤ selfFERow d f 14 + selfFERow d f 16 + selfFERow d f 18 :=
  add_nonneg (add_nonneg (fe_nonneg hd f (by decide)) (fe_nonneg hd f (by decide)))
    (fe_nonneg hd f (by decide))

private theorem fe_rows_1 (f : ℕ → ℝ) :
    -3.8 * f 6 ^ 2 ≤ ∑ i ∈ Finset.range 6, selfFERow 0.01 f (2 * i + 8) := by
  have h8 : -3.8 * f 6 ^ 2 ≤ selfFERow 0.01 f 8 + (-3.41) * f 8 ^ 2 := by
    exact self_fe_pivot 8 (by decide) 0.01 (-3.8) (-3.41) f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h10 : -3.41 * f 8 ^ 2 ≤ selfFERow 0.01 f 10 + (-2.7) * f 10 ^ 2 := by
    exact self_fe_pivot 10 (by decide) 0.01 (-3.41) (-2.7) f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h12 : -2.7 * f 10 ^ 2 ≤ selfFERow 0.01 f 12 + (-1.79) * f 12 ^ 2 := by
    exact self_fe_pivot 12 (by decide) 0.01 (-2.7) (-1.79) f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h14 : -1.79 * f 12 ^ 2 ≤ selfFERow 0.01 f 14 + (-0.878) * f 14 ^ 2 := by
    exact self_fe_pivot 14 (by decide) 0.01 (-1.79) (-0.878) f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h16 : -0.878 * f 14 ^ 2 ≤ selfFERow 0.01 f 16 + (-0.193) * f 16 ^ 2 := by
    exact self_fe_pivot 16 (by decide) 0.01 (-0.878) (-0.193) f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h18 : -0.193 * f 16 ^ 2 ≤ selfFERow 0.01 f 18 := by
    simpa only [zero_mul, add_zero] using self_fe_pivot 18 (by decide) 0.01 (-0.193) 0 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  norm_num [Finset.sum_range_succ]
  linarith only [h8, h10, h12, h14, h16, h18]

private theorem fe_rows_2 (f : ℕ → ℝ) :
    -1.8 * f 6 ^ 2 ≤ ∑ i ∈ Finset.range 6, selfFERow 0.02 f (2 * i + 8) := by
  have h8 : -1.8 * f 6 ^ 2 ≤ selfFERow 0.02 f 8 + (-0.96) * f 8 ^ 2 := by
    exact self_fe_pivot 8 (by decide) 0.02 (-1.8) (-0.96) f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h10 : -0.96 * f 8 ^ 2 ≤ selfFERow 0.02 f 10 + (-0.206) * f 10 ^ 2 := by
    exact self_fe_pivot 10 (by decide) 0.02 (-0.96) (-0.206) f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h12 : -0.206 * f 10 ^ 2 ≤ selfFERow 0.02 f 12 := by
    simpa only [zero_mul, add_zero] using self_fe_pivot 12 (by decide) 0.02 (-0.206) 0 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  norm_num [Finset.sum_range_succ]
  linarith only [h8, h10, h12, fe_rows_nonneg (by norm_num : (0.02 : ℝ) ≤ 0.02) f]

private theorem fe_rows_3 (f : ℕ → ℝ) :
    0 * f 6 ^ 2 ≤ ∑ i ∈ Finset.range 6, selfFERow 0.04 f (2 * i + 8) := by
  have h8 : 0 * f 6 ^ 2 ≤ selfFERow 0.04 f 8 + 2.25 * f 8 ^ 2 := by
    exact self_fe_pivot 8 (by decide) 0.04 0 2.25 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h10 : 2.25 * f 8 ^ 2 ≤ selfFERow 0.04 f 10 + 2.35 * f 10 ^ 2 := by
    exact self_fe_pivot 10 (by decide) 0.04 2.25 2.35 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h12 : 2.35 * f 10 ^ 2 ≤ selfFERow 0.04 f 12 := by
    simpa only [zero_mul, add_zero] using self_fe_pivot 12 (by decide) 0.04 2.35 0 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  norm_num [Finset.sum_range_succ]
  linarith only [h8, h10, h12, fe_rows_nonneg (by norm_num : (0.02 : ℝ) ≤ 0.04) f]

private theorem fe_rows_4 (f : ℕ → ℝ) :
    5.1 * f 6 ^ 2 ≤ ∑ i ∈ Finset.range 6, selfFERow 0.075 f (2 * i + 8) := by
  have h8 : 5.1 * f 6 ^ 2 ≤ selfFERow 0.075 f 8 + 7.39 * f 8 ^ 2 := by
    exact self_fe_pivot 8 (by decide) 0.075 5.1 7.39 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h10 : 7.39 * f 8 ^ 2 ≤ selfFERow 0.075 f 10 + 6.67 * f 10 ^ 2 := by
    exact self_fe_pivot 10 (by decide) 0.075 7.39 6.67 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h12 : 6.67 * f 10 ^ 2 ≤ selfFERow 0.075 f 12 := by
    simpa only [zero_mul, add_zero] using self_fe_pivot 12 (by decide) 0.075 6.67 0 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  norm_num [Finset.sum_range_succ]
  linarith only [h8, h10, h12, fe_rows_nonneg (by norm_num : (0.02 : ℝ) ≤ 0.075) f]

private theorem fe_rows_5 (f : ℕ → ℝ) :
    10 * f 6 ^ 2 ≤ ∑ i ∈ Finset.range 6, selfFERow 0.125 f (2 * i + 8) := by
  have h8 : 10 * f 6 ^ 2 ≤ selfFERow 0.125 f 8 + 13.87 * f 8 ^ 2 := by
    exact self_fe_pivot 8 (by decide) 0.125 10 13.87 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h10 : 13.87 * f 8 ^ 2 ≤ selfFERow 0.125 f 10 + 12.5 * f 10 ^ 2 := by
    exact self_fe_pivot 10 (by decide) 0.125 13.87 12.5 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h12 : 12.5 * f 10 ^ 2 ≤ selfFERow 0.125 f 12 := by
    simpa only [zero_mul, add_zero] using self_fe_pivot 12 (by decide) 0.125 12.5 0 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  norm_num [Finset.sum_range_succ]
  linarith only [h8, h10, h12, fe_rows_nonneg (by norm_num : (0.02 : ℝ) ≤ 0.125) f]

private theorem fe_rows_6 (f : ℕ → ℝ) :
    15.5 * f 6 ^ 2 ≤ ∑ i ∈ Finset.range 6, selfFERow 0.2 f (2 * i + 8) := by
  have h8 : 15.5 * f 6 ^ 2 ≤ selfFERow 0.2 f 8 + 22.1 * f 8 ^ 2 := by
    exact self_fe_pivot 8 (by decide) 0.2 15.5 22.1 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h10 : 22.1 * f 8 ^ 2 ≤ selfFERow 0.2 f 10 + 20.6 * f 10 ^ 2 := by
    exact self_fe_pivot 10 (by decide) 0.2 22.1 20.6 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h12 : 20.6 * f 10 ^ 2 ≤ selfFERow 0.2 f 12 := by
    simpa only [zero_mul, add_zero] using self_fe_pivot 12 (by decide) 0.2 20.6 0 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  norm_num [Finset.sum_range_succ]
  linarith only [h8, h10, h12, fe_rows_nonneg (by norm_num : (0.02 : ℝ) ≤ 0.2) f]

private theorem fe_rows_7 (f : ℕ → ℝ) :
    23 * f 6 ^ 2 ≤ ∑ i ∈ Finset.range 6, selfFERow 0.35 f (2 * i + 8) := by
  have h8 : 23 * f 6 ^ 2 ≤ selfFERow 0.35 f 8 + 34.7 * f 8 ^ 2 := by
    exact self_fe_pivot 8 (by decide) 0.35 23 34.7 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h10 : 34.7 * f 8 ^ 2 ≤ selfFERow 0.35 f 10 + 34.8 * f 10 ^ 2 := by
    exact self_fe_pivot 10 (by decide) 0.35 34.7 34.8 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h12 : 34.8 * f 10 ^ 2 ≤ selfFERow 0.35 f 12 := by
    simpa only [zero_mul, add_zero] using self_fe_pivot 12 (by decide) 0.35 34.8 0 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  norm_num [Finset.sum_range_succ]
  linarith only [h8, h10, h12, fe_rows_nonneg (by norm_num : (0.02 : ℝ) ≤ 0.35) f]

private theorem fe_rows_8 (f : ℕ → ℝ) :
    31 * f 6 ^ 2 ≤ ∑ i ∈ Finset.range 6, selfFERow 0.6 f (2 * i + 8) := by
  have h8 : 31 * f 6 ^ 2 ≤ selfFERow 0.6 f 8 + 49 * f 8 ^ 2 := by
    exact self_fe_pivot 8 (by decide) 0.6 31 49 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h10 : 49 * f 8 ^ 2 ≤ selfFERow 0.6 f 10 + 53.9 * f 10 ^ 2 := by
    exact self_fe_pivot 10 (by decide) 0.6 49 53.9 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h12 : 53.9 * f 10 ^ 2 ≤ selfFERow 0.6 f 12 := by
    simpa only [zero_mul, add_zero] using self_fe_pivot 12 (by decide) 0.6 53.9 0 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  norm_num [Finset.sum_range_succ]
  linarith only [h8, h10, h12, fe_rows_nonneg (by norm_num : (0.02 : ℝ) ≤ 0.6) f]

private theorem fe_rows_9 (f : ℕ → ℝ) :
    38 * f 6 ^ 2 ≤ ∑ i ∈ Finset.range 6, selfFERow 1 f (2 * i + 8) := by
  have h8 : 38 * f 6 ^ 2 ≤ selfFERow 1 f 8 + 63.2 * f 8 ^ 2 := by
    exact self_fe_pivot 8 (by decide) 1 38 63.2 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h10 : 63.2 * f 8 ^ 2 ≤ selfFERow 1 f 10 + 76.4 * f 10 ^ 2 := by
    exact self_fe_pivot 10 (by decide) 1 63.2 76.4 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  have h12 : 76.4 * f 10 ^ 2 ≤ selfFERow 1 f 12 := by
    simpa only [zero_mul, add_zero] using self_fe_pivot 12 (by decide) 1 76.4 0 f
      (by norm_num [selfFEWeight]) (by norm_num [selfFEWeight])
  norm_num [Finset.sum_range_succ]
  linarith only [h8, h10, h12, fe_rows_nonneg (by norm_num : (0.02 : ℝ) ≤ 1) f]

/-- The row G at all knots of (FE2), including the two negative entries. -/
theorem self_fe_rows (f : ℕ → ℝ) :
    let R := fun d => ∑ i ∈ Finset.range 6, selfFERow d f (2 * i + 8)
    (-3.8) * f 6 ^ 2 ≤ R 0.01 ∧
    -1.8 * f 6 ^ 2 ≤ R 0.02 ∧
    0 * f 6 ^ 2 ≤ R 0.04 ∧
    5.1 * f 6 ^ 2 ≤ R 0.075 ∧
    10 * f 6 ^ 2 ≤ R 0.125 ∧
    15.5 * f 6 ^ 2 ≤ R 0.2 ∧
    23 * f 6 ^ 2 ≤ R 0.35 ∧
    31 * f 6 ^ 2 ≤ R 0.6 ∧
    38 * f 6 ^ 2 ≤ R 1 := by
  intro R
  exact ⟨fe_rows_1 f, fe_rows_2 f, fe_rows_3 f, fe_rows_4 f, fe_rows_5 f, fe_rows_6 f,
    fe_rows_7 f, fe_rows_8 f, fe_rows_9 f⟩

end HarmonicMap
