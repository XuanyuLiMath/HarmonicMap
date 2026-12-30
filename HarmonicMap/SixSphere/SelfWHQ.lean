module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# Cost of the first mixed term in (4C.5)

III.4E.2 and (FR4), `main.tex` lines 15245–15256 and 19792–19802.
The moment budget bounds the squared coupling by a concave quadratic
in the strong moment ratio. Its maximum is strictly below 64.
-/

public section

namespace HarmonicMap

/-- The squared multiplier for the first interaction, uniformly in height. -/
theorem self_wh_q (l x R P j : ℝ) (hl : 0 ≤ l) (hx : 0 ≤ x) (hR : 0 ≤ R)
    (hP : 0 ≤ P) (hl' : l ≤ 0.10) (hx' : x ≤ 1) (hs : P + R ≤ 1 - 1.63 * l)
    (hj : j ^ 2 ≤ 0.1104 * P) :
    (62.5 * j * (Real.sqrt (l * x) + 0.369 * Real.sqrt R)) ^ 2 ≤
        431.25 * P * (0.4785 - 0.3873 * P) ∧
      431.25 * P * (0.4785 - 0.3873 * P) < 64 := by
  have hw : (Real.sqrt (l * x) + 0.369 * Real.sqrt R) ^ 2 ≤
      1.543 * l + 0.3873 * R := by
    linarith only [sq_nonneg (0.543 * Real.sqrt (l * x) - 0.369 * Real.sqrt R),
      Real.sq_sqrt (mul_nonneg hl hx), Real.sq_sqrt hR, mul_le_of_le_one_right hl hx', hR]
  have hj' : (62.5 * j) ^ 2 ≤ 431.25 * P := by
    rw [mul_pow]
    linarith only [hj]
  constructor
  · rw [mul_pow]
    exact mul_le_mul hj' (by linarith only [hw, hs, hl']) (sq_nonneg _) (by linarith only [hP])
  · linarith only [sq_nonneg (2 * 0.3873 * P - 0.4785)]

/-- Charge two units to the strong mode in degrees two and three, and 3.2 thereafter. -/
theorem self_wh_q_young {Q : ℝ} (hQ : Q ^ 2 ≤ 64) (X Y : ℝ) :
    Q * X * Y ≤ 2 * X ^ 2 + Q ^ 2 / 8 * Y ^ 2 ∧
      Q * X * Y ≤ 3.2 * X ^ 2 + 5 * Y ^ 2 := by
  constructor
  · linarith only [sq_nonneg (4 * X - Q * Y)]
  · linarith only [sq_nonneg (6.4 * X - Q * Y), mul_le_mul_of_nonneg_right hQ (sq_nonneg Y)]

end HarmonicMap
