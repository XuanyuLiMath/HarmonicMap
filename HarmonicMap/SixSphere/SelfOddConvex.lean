module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# The strong even-angular block in (RE4)

III.3B.2, `main.tex` lines 12230–12259. An affine bound for the
degree-five charge and a weighted square for the mixed term suffice
on the entire interval of the spread.
-/

public section

namespace HarmonicMap

/-- The degree-three coefficient retained after paying for the first
adjacent odd pair in (RE4). -/
theorem self_odd_convex {m a b : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243) :
    let G := 63 * 5 * 4 / (2 * 13 * 15 : ℝ)
    let h := 16 * 13 / (9 : ℝ)
    let L := G * (2 * 11.5 ^ 2 / 63 + 0.6 * (2 * 18 ^ 2 / 9 + 2 * h ^ 2 / 3) * m ^ 2) /
      (17.72 + 18.9 * m)
    3.372 * a ^ 2 + 2 * 3.47 * m * a * b + (1.012 + 13.41 * m) * b ^ 2 +
      L * (a ^ 2 + b ^ 2) ≤ (18 - 13.5 * (1 - m)) * (a ^ 2 + b ^ 2) := by
  intro G h L
  have hp : 0 < 17.72 + 18.9 * m := by linarith only [hm]
  have hL : L ≤ 0.77 + 8.4 * m := by
    unfold L G h
    rw [div_le_iff₀ hp]
    linarith only [hm, mul_nonneg hm (sub_nonneg.mpr hm')]
  have hw := mul_le_mul_of_nonneg_right hL (add_nonneg (sq_nonneg a) (sq_nonneg b))
  linarith only [hw, mul_nonneg hm (sq_nonneg (3 * a - 2 * b)),
    mul_le_mul_of_nonneg_right hm' (sq_nonneg a),
    mul_le_mul_of_nonneg_right hm' (sq_nonneg b), sq_nonneg a, sq_nonneg b]

end HarmonicMap
