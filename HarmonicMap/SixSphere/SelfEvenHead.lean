module

public import HarmonicMap.SixSphere.SelfEvenEightScalar
import HarmonicMap.SixSphere.SelfOddPair
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The first two pairings in the even tail

III.3C.1, `main.tex` lines 12429–12469. In (RE8), retaining the degree-four
term leaves two successive scalar bounds for degrees four, six and eight.
-/

public section

namespace HarmonicMap

private theorem even_head_young {x y a b c : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c ^ 2 ≤ b * a) :
    2 * (c * Real.sqrt (x * y)) ≤ a * x + b * y := by
  refine self_odd_young (mul_nonneg ha hx) (mul_nonneg hb hy) ?_
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hx hy)]
  exact (mul_le_mul_of_nonneg_right hc (mul_nonneg hx hy)).trans_eq (by ring)

/-- The degree-four and degree-six pairings leave the coefficient in (RE8). -/
theorem self_even_head {m H x y z c : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hH : 0.9045 ≤ H) (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hc : c ^ 2 ≤ 3.706 * (3.60 + 547 * m ^ 2) * x * y) :
    (22.8 * H + 4.95 + 20.5 * m) * x + 2 * c +
        1.9 * (12.51 * Real.sqrt (x * y) + 10 * Real.sqrt (y * z)) +
        2 * (63.3 * m * Real.sqrt (y * z)) ≤
      (1.9 * (12 * H + 10.5) - 6 - 8 / 15 * 9.86 + 36 * m) * x +
        (1.9 * (42 * H + 5.5) - 6 - 9.86 + 66 * m) * y + (67 + 27 * m) * z := by
  obtain ⟨h₈, h₆⟩ := self_even_eight_scalar hm hm'
  have hxy := even_head_young hx hy (by linarith only [hm]) (by positivity) h₆
  have hyz := even_head_young hy hz (by linarith only [hm]) (by positivity) h₈
  have hroot : c ≤ Real.sqrt (3.706 * (3.60 + 547 * m ^ 2)) * Real.sqrt (x * y) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (mul_nonneg hx hy), ← mul_assoc]
    exact hc
  linarith only [hxy, hyz, hroot, Real.sqrt_nonneg (x * y), mul_le_mul_of_nonneg_right hH hy]

end HarmonicMap
