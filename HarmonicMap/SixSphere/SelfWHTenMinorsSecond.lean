module

public import HarmonicMap.Defs.SelfAW
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# The two minors of Q2 in (WH10)

III.4F.3 of `main.tex`. Expand in the Bernstein basis on the
whole interval after subtracting the two lower bounds in the table.
-/

public section

namespace HarmonicMap

/-- Positivity of the first diagonal and determinant for Q2. -/
theorem self_wh_ten_minors_second (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let z := 2.70 + 1.6 * x ^ 2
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
        4 + (52456356 * (1 - x) ^ 2 +
          55157412 * x * (1 - x) +
          1788081 * x ^ 2) /
          8639680 := by
      unfold A z u v p q
      ring
    rw [he]
    positivity
  · have he : A * B - C ^ 2 =
        55 + (1294993160 * (1 - x) ^ 4 +
          8037783133943 * x * (1 - x) ^ 3 +
          16543896664816 * x ^ 2 * (1 - x) ^ 2 +
          9535957580443 * x ^ 3 * (1 - x) +
          718644076410 * x ^ 4) /
          1666162288 := by
      unfold A B C z u v p q P Q
      ring
    rw [he]
    positivity

end HarmonicMap
