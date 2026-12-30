module

public import HarmonicMap.SixSphere.SelfWHSeven
public import HarmonicMap.SixSphere.SelfWHEight
import Mathlib.Tactic.Ring

/-!
# Combining the source pairings of (WH6)

III.4F.2 of `main.tex`, (WH7) and (WH8). The linear angular
tests contribute the common factor 1/√6. Collecting the two
projection bounds in each pairing gives the scalar source estimates.
-/

public section

namespace HarmonicMap

/-- The even source cost from the two linear pairings. -/
theorem self_wh_six_cost_even (X V α s p q A B : ℝ)
    (hs : 12 * X ^ 2 + 160 * V ^ 2 ≤ s)
    (ha : |A| ≤ (1.7 * p + 43 * q) * (X / Real.sqrt 6))
    (hb : |B| ≤ (56.5 * p + 11.5 * q) * (V / Real.sqrt 6)) :
    |α * (A + B)| ≤ p ^ 2 + 32.35 * s * q ^ 2 +
      α ^ 2 * (1.7 * X + 56.5 * V) ^ 2 / 24 + 0.20 * α ^ 2 := by
  refine le_trans ?_ (self_wh_seven X V (α ^ 2) s p q (sq_nonneg _) hs)
  rw [abs_mul, Real.sqrt_sq_eq_abs]
  refine (mul_le_mul_of_nonneg_left ((abs_add_le A B).trans (add_le_add ha hb))
    (abs_nonneg α)).trans_eq ?_
  ring

/-- The four entries of the odd source give the cost in (WH8). -/
theorem self_wh_six_cost_odd (X V b v s p q A B C D : ℝ)
    (hs : 12 * X ^ 2 + 160 * V ^ 2 ≤ s)
    (ha : |A| ≤ (29 * p + 51 * q) * (X / Real.sqrt 6))
    (hb : |B| ≤ (50 * p + 31 * q) * (X / Real.sqrt 6))
    (hc : |C| ≤ (142 * p + 33 * q) * (V / Real.sqrt 6))
    (hd : |D| ≤ (65 * p + 60 * q) * (V / Real.sqrt 6)) :
    |b * A + v * B + b * C + v * D| ≤ (15 + 8 * s) * p ^ 2 + (25 + 13.25 * s) * q ^ 2 +
      s / (1 + 0.53 * s) * (Real.sqrt 0.8 * |b| + Real.sqrt 0.83 * |v|) ^ 2 := by
  have hmul (w : ℝ) {y z : ℝ} (hy : |y| ≤ z) : |w * y| ≤ |w| * z := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hy (abs_nonneg w)
  have h₁ := (abs_add_le _ _).trans (add_le_add (hmul b ha) (hmul v hb))
  have h₂ := (abs_add_le _ _).trans (add_le_add h₁ (hmul b hc))
  have h₃ := (abs_add_le _ _).trans (add_le_add h₂ (hmul v hd))
  refine h₃.trans (le_trans (le_of_eq ?_)
    (self_wh_eight X V |b| |v| s p q (abs_nonneg _) (abs_nonneg _) hs))
  ring

end HarmonicMap
