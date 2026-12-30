module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Diagonal bounds in angular degrees at least three

III.4E.1, `main.tex` lines 15124–15149. The two lowest high
degrees pay for their pairings with degrees two and three. In
degree three use the tangent of the reciprocal term at 0.77.
-/

public section

namespace HarmonicMap

/-- The high diagonal retains three times the eigenvalue after the two pairings. -/
theorem self_wj_high (n : ℕ) (hn : 4 ≤ n) (r : ℝ) (hr : 0 ≤ r) :
    let L : ℝ := (n : ℝ) * (n + 4)
    let q : ℝ := if n = 4 then 100 else if n = 5 then 160 else 0
    3 * L + q * r ≤ -47.29 - 42.45 * r ^ 2 + L * (5.815 + 7.98 * r ^ 2) -
      Real.sqrt 20 * 7.114 * r := by
  intro L q
  have hs : Real.sqrt 20 ≤ 4.49 := Real.sqrt_le_iff.mpr (by norm_num)
  have ht : Real.sqrt 20 * 7.114 * r ≤ 32 * r :=
    mul_le_mul_of_nonneg_right (by linarith only [hs]) hr
  by_cases h : n = 4
  · have hL : L = 32 := by norm_num [L, h]
    have hq : q = 100 := ite_eq_left h
    rw [hL, hq]
    linarith only [ht, sq_nonneg (3 * r - 1), sq_nonneg r]
  · have hn' : (5 : ℝ) ≤ n := by exact_mod_cast (show 5 ≤ n by omega)
    have hL : 45 ≤ L := by
      unfold L
      linarith only [hn', sq_nonneg ((n : ℝ) - 5)]
    have hq : q ≤ 160 := by
      unfold q
      rw [ite_eq_right h]
      split <;> norm_num
    linarith only [ht, hL, mul_le_mul_of_nonneg_right hL (sq_nonneg r),
      mul_le_mul_of_nonneg_right hq hr, sq_nonneg (3 * r - 1), sq_nonneg r]

/-- The degree-three cost stays above 82 for every positive radius. -/
theorem self_wj_three {r : ℝ} (hr : 0 < r) :
    82 < 74.82 + 125.13 * r ^ 2 + 16.35 / r ^ 2 - 122 * r := by
  have ht : 16.35 * (3 * 0.77 - 2 * r) ≤ 0.77 ^ 3 * (16.35 / r ^ 2) := by
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sq_pos_of_pos hr)).mpr
    linarith only [mul_nonneg (sq_nonneg (r - 0.77))
      (show 0 ≤ 2 * r + 0.77 by linarith only [hr])]
  linarith only [ht, sq_nonneg (r - 0.775), sq_nonneg r]

end HarmonicMap
