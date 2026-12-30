module

public import HarmonicMap.Defs.SelfAW
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# The two minors of QE in (WH10)

III.4F.3 of `main.tex`. Expand in the Bernstein basis on the
whole interval after subtracting the two lower bounds in the table.
-/

public section

namespace HarmonicMap

/-- Positivity of the first diagonal and determinant for QE. -/
theorem self_wh_ten_minors_even (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let s := 1 - x
    let d := 6 * (6 * s + 1)
    let z := d * (5.5 - 2 * x)
    let u := s
    let v := d * (s / 18)
    let p := selfAWC 0 1 2 x
    let P := selfAWC 0 0 10 x
    let q := selfAWC 6 1 2 x
    let Q := selfAWC 6 0 10 x
    let A := z * (0.15 / 0.03857) - u * p ^ 2 - v * q ^ 2
    let B := z * (6.5 / 0.03857) - u * P ^ 2 - v * Q ^ 2
    let C := u * p * P + v * q * Q
    0 < A ∧ 0 < A * B - C ^ 2 := by
  intro s d z u v p P q Q A B C
  have hs := sub_nonneg.mpr hx'
  constructor
  · have he : A =
        81 + (11813685950016 * (1 - x) ^ 6 +
          46929804316032 * x * (1 - x) ^ 5 +
          60048410520128 * x ^ 2 * (1 - x) ^ 4 +
          33547991012352 * x ^ 3 * (1 - x) ^ 3 +
          15794270153493 * x ^ 4 * (1 - x) ^ 2 +
          7196384663378 * x ^ 5 * (1 - x) +
          17357760000 * x ^ 6) /
          25919040000 := by
      unfold A z u v p q d s selfAWC selfWRSixA
      ring
    rw [he]
    positivity
  · have he : A * B - C ^ 2 =
        289030 + (10534069911935072300 * (1 - x) ^ 8 +
          230415193959241676860 * x * (1 - x) ^ 7 +
          498118696250463071043 * x ^ 2 * (1 - x) ^ 6 +
          443368242313791843778 * x ^ 3 * (1 - x) ^ 5 +
          383089549615522688356 * x ^ 4 * (1 - x) ^ 4 +
          366883343172128013650 * x ^ 5 * (1 - x) ^ 3 +
          177583913816709232589 * x ^ 6 * (1 - x) ^ 2 +
          28663343069687130000 * x ^ 7 * (1 - x) +
          11138993600000 * x ^ 8) /
          16661622880000 := by
      unfold A B C z u v p q P Q d s selfAWC selfWRSixA
      ring
    rw [he]
    positivity

end HarmonicMap
