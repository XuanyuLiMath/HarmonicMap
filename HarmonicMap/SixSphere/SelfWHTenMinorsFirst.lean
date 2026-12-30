module

public import HarmonicMap.Defs.SelfAW
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# The two minors of Q1 in (WH10)

III.4F.3 of `main.tex`. Expand in the Bernstein basis on the
whole interval after subtracting the two lower bounds in the table.
-/

public section

namespace HarmonicMap

/-- Positivity of the first diagonal and determinant for Q1. -/
theorem self_wh_ten_minors_first (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let z := (4.25 : ℝ)
    let u := (31.25 : ℝ)
    let v := 20 * x * (1 - x)
    let p := (-0.01 : ℝ) + (x - 1 / 7) * 0.75
    let P := (-3.5 : ℝ) + (x - 1 / 7) * 1.5
    let q := (0.75 : ℝ)
    let Q := (1.5 : ℝ)
    let A := z * (0.15 / 0.03857) - u * p ^ 2 - v * q ^ 2
    let B := z * (6.5 / 0.03857) - u * P ^ 2 - v * Q ^ 2
    let C := u * p * P + v * q * Q
    0 < A ∧ 0 < A * B - C ^ 2 := by
  intro z u v p P q Q A B C
  have hs := sub_nonneg.mpr hx'
  constructor
  · have he : A =
        4 + (104536356 * (1 - x) ^ 2 +
          159317412 * x * (1 - x) +
          108081 * x ^ 2) /
          8639680 := by
      unfold A z u v p q
      ring
    rw [he]
    positivity
  · have he : A * B - C ^ 2 =
        341 + (6771673532292 * (1 - x) ^ 2 +
          22114898478387 * x * (1 - x) +
          649766667 * x ^ 2) /
          1666162288 := by
      unfold A B C z u v p q P Q
      ring
    rw [he]
    positivity

end HarmonicMap
