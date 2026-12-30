module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Two estimates for the degree-two mixed term

III.4E.3, `main.tex` lines 15369–15382. Two choices of weights in
Cauchy's inequality give the two charges before (WJ3). Both estimates
hold at every nonnegative squared height.
-/

public section

namespace HarmonicMap

/-- Separate the strong moment ratio and the height contribution in the cost of Q. -/
theorem self_wd_charge (j l x R P : ℝ) (hl : 0 ≤ l) (hx : 0 ≤ x) (hR : 0 ≤ R)
    (hP : 0 ≤ P) (hj : j ^ 2 ≤ 0.1104 * P) :
    let Q := 62.5 * j * (Real.sqrt (l * x) + 0.369 * Real.sqrt R)
    Q ^ 2 / 8 ≤ P * (11.02 * R + 162 * x * l) ∧
      Q ^ 2 / 8 ≤ P * (14.68 * R + 108 * x * l) := by
  intro Q
  have h := mul_nonneg hl hx
  have hQ : Q ^ 2 / 8 ≤ P * (431.25 / 8 * (Real.sqrt (l * x) + 0.369 * Real.sqrt R) ^ 2) := by
    unfold Q
    linarith only [mul_le_mul_of_nonneg_right hj
      (sq_nonneg (Real.sqrt (l * x) + 0.369 * Real.sqrt R))]
  constructor
  · refine hQ.trans (mul_le_mul_of_nonneg_left ?_ hP)
    linarith only [sq_nonneg (2 * Real.sqrt (l * x) - 0.369 * Real.sqrt R),
      Real.sq_sqrt h, Real.sq_sqrt hR, h, hR]
  · refine hQ.trans (mul_le_mul_of_nonneg_left ?_ hP)
    linarith only [sq_nonneg (Real.sqrt (l * x) - 0.369 * Real.sqrt R),
      Real.sq_sqrt h, Real.sq_sqrt hR, h, hR]

end HarmonicMap
