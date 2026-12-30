module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The comparison product for the first six axes

In `main.tex` III.1.20, lines 8921–8958, substitute the two-point
variance `V = (b - y) (y - 0.53)` in both moments. The resulting
quadratic in `b` needs only the uniform bound `b ≤ 1.33`.
-/

public section

namespace HarmonicMap

/-- The cubic moment controls the reciprocal moment times the interpolation denominator. -/
theorem self_g_twelve_product {y V : ℝ} (hy : 1.14 ≤ y) (hy' : y ≤ 7 / 6)
    (hV : 0 ≤ V) (hV' : V ≤ 0.103) :
    let b := y + V / (y - 0.53)
    let P := y ^ 3 + V * (y + 0.53 + b)
    let I := (1 + V / (0.53 * b)) / y
    (0.53 * b ^ 2 * 1.89) * I ≤ P := by
  intro b P I
  have hy0 : 0 < y := by linarith only [hy]
  have hg : 0 < y - 0.53 := by linarith only [hy]
  have hb0 : 0 < b := by unfold b; positivity
  have hb : b ≤ 1.33 := by
    unfold b
    rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hg]
    linarith only [hV', hy, hy', mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr hy')]
  have hv : V = (b - y) * (y - 0.53) := by
    unfold b
    rw [add_sub_cancel_left, div_mul_cancel₀ _ hg.ne']
  have hi : (0.53 * b ^ 2 * 1.89) * I = 1.89 * b * (b - y + 0.53) := by
    unfold I
    rw [hv]
    field_simp
    ring
  rw [hi]
  unfold P
  rw [hv]
  linarith only [hy, hb, mul_le_mul_of_nonneg_right hy hb0.le,
    mul_le_mul_of_nonneg_right hy (sq_nonneg b), mul_le_mul_of_nonneg_left hb hb0.le]

end HarmonicMap
