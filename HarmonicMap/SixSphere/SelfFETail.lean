module

public import HarmonicMap.Defs.SelfFE
public import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Truncation of the even angular average

III.5C.2 of `main.tex`, (5C.2). The first six rows starting at degree
eight are retained without a sign condition. From degree twenty on,
both squared terms have nonnegative coefficients even at d = 0.01.
-/

public section

namespace HarmonicMap

private theorem fe_row_nonneg {d : ℝ} (hd : 0.01 ≤ d) (f : ℕ → ℝ)
    {j : ℕ} (hj : 20 ≤ j) : 0 ≤ selfFERow d f j := by
  have h : (20 : ℝ) ≤ j := by exact_mod_cast hj
  have hw : 0 ≤ selfFEWeight j := by
    unfold selfFEWeight
    linarith only [h, sq_nonneg ((j : ℝ) - 20)]
  have hc : 0 ≤ d * ((j : ℝ) * (j + 5)) - 4.4 := by
    linarith only [h, sq_nonneg ((j : ℝ) - 20),
      mul_le_mul_of_nonneg_right hd (show 0 ≤ (j : ℝ) * (j + 5) by positivity)]
  exact add_nonneg (mul_nonneg hw (sq_nonneg _)) (mul_nonneg hc (sq_nonneg _))

/-- Starting the elimination with zero at degree twenty gives a lower bound. -/
theorem self_fe_tail {d : ℝ} (hd : 0.01 ≤ d) (f : ℕ → ℝ)
    (hs : Summable (fun n : ℕ => selfFERow d f (2 * n + 8))) :
    (∑ i ∈ Finset.range 6, selfFERow d f (2 * i + 8)) ≤
      ∑' n : ℕ, selfFERow d f (2 * n + 8) := by
  rw [← hs.sum_add_tsum_nat_add 6]
  exact le_add_of_nonneg_right (tsum_nonneg fun n => fe_row_nonneg hd f (by omega))

/-- Separate the two remaining degrees from the series used in the elimination. -/
theorem self_fe_split {d : ℝ} (f : ℕ → ℝ)
    (hs : Summable (fun n : ℕ => selfFERow d f (2 * n + 4))) :
    Summable (fun n : ℕ => selfFERow d f (2 * n + 8)) ∧
      (∑' n : ℕ, selfFERow d f (2 * n + 4)) =
        selfFERow d f 4 + selfFERow d f 6 + ∑' n : ℕ, selfFERow d f (2 * n + 8) := by
  have h (n : ℕ) : 2 * (n + 2) + 4 = 2 * n + 8 := by omega
  constructor
  · simpa only [h] using (summable_nat_add_iff 2).mpr hs
  · rw [← hs.sum_add_tsum_nat_add 2, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [h]

end HarmonicMap
