module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The reciprocal chords in the fixed inverse

III.7B.3 of `main.tex`. Keep the decrement on the first squared
coordinate. The remaining terms use the initial denominator.
-/

public section

namespace HarmonicMap

/-- Bound a charge in (7B.3) by its initial value less a multiple of q. -/
theorem self_nd_chord {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 0.70) (a b x y : ℝ)
    (ha : 0 < a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x + y) ^ 2 / (4 * (a + b * q)) ≤
      (x + y) ^ 2 / (4 * a) - b * q * x ^ 2 / (4 * a * (a + 0.70 * b)) := by
  have hr : a + b * q ≤ a + 0.70 * b := by
    linarith only [mul_le_mul_of_nonneg_left hq' hb]
  have hs := pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) 2
  have ht := mul_le_mul_of_nonneg_left
    (mul_le_mul hs hr (by positivity) (sq_nonneg _)) (mul_nonneg hb hq)
  field_simp
  linarith only [ht]

end HarmonicMap
