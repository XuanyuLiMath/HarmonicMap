module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The reciprocal chord for the third symmetric bound

III.7C.4 of `main.tex`, (FR1). The upper chord of the reciprocal on
[32.4, 55.5] gives affine lower bounds for H₃ at both endpoints in q.
-/

public section

namespace HarmonicMap

/-- The two affine bounds on H₃ at q = 0 and q = 14.2. -/
theorem self_mm_chord {ν x z : ℝ} (hν : 0 ≤ ν) (hx : 0 ≤ x) (hz : 0 ≤ z)
    (hl : 32.4 ≤ 32.4 + 2337 * ν - 972 * x + 1258 * z)
    (hu : 32.4 + 2337 * ν - 972 * x + 1258 * z ≤ 55.5) :
    let D := 32.4 + 2337 * ν - 972 * x + 1258 * z
    let V := 17.67 - 1320 * ν - 886 * x - 936 * z
    10.81 - 1032 * ν - 1007 * x - 782 * z ≤ V - 29.795 ^ 2 / (4 * D) ∧
      2.73 - 692 * ν - 1148 * x - 598 * z ≤ V - (29.795 + 14.2) ^ 2 / (4 * D) := by
  intro D V
  change 32.4 ≤ D at hl
  change D ≤ 55.5 at hu
  have hD : 0 < D := by linarith only [hl]
  have chord (a w : ℝ) (h : a ^ 2 * (32.4 + 55.5 - D) ≤ w * (4 * 32.4 * 55.5)) :
      a ^ 2 / (4 * D) ≤ w := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right h hD.le, mul_nonneg (sq_nonneg a)
      (mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu))]
  constructor
  · rw [le_sub_comm]
    apply chord
    unfold V D
    linarith only [hν, hx, hz]
  · rw [le_sub_comm]
    apply chord
    unfold V D
    linarith only [hν, hx, hz]

end HarmonicMap
