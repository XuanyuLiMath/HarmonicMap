module

public import HarmonicMap.Defs.SelfAW
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# The two minors of QO in (WH10)

III.4F.3 of `main.tex`. Expand in the Bernstein basis on the
whole interval after subtracting the two lower bounds in the table.
-/

public section

namespace HarmonicMap

/-- Positivity of the first diagonal and determinant for QO. -/
theorem self_wh_ten_minors_odd (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    let s := 1 - x
    let d := 6 * (10 * s + 2)
    let z := d * (5.65 - 1.7 * x)
    let u := s
    let v := d * (5 * s / 72)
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
        184 + (16827625963776 * (1 - x) ^ 6 +
          57385374828480 * x * (1 - x) ^ 5 +
          50332654354560 * x ^ 2 * (1 - x) ^ 4 +
          3073598624560 * x ^ 3 * (1 - x) ^ 3 +
          852119802980 * x ^ 4 * (1 - x) ^ 2 +
          7561239327151 * x ^ 5 * (1 - x) +
          7053312000 * x ^ 6) /
          20735232000 := by
      unfold A z u v p q d s selfAWC selfWRSixA
      ring
    rw [he]
    positivity
  · have he : A * B - C ^ 2 =
        614479 + (20690148171575689400 * (1 - x) ^ 8 +
          205391288725721760580 * x * (1 - x) ^ 7 +
          220544016368364832934 * x ^ 2 * (1 - x) ^ 6 +
          178569983356111 * x ^ 3 * (1 - x) ^ 5 +
          345397939762956822829 * x ^ 4 * (1 - x) ^ 4 +
          755508318211214657061 * x ^ 5 * (1 - x) ^ 3 +
          467048706454039927089 * x ^ 6 * (1 - x) ^ 2 +
          98504168642136315500 * x ^ 7 * (1 - x) +
          5718560733728192000 * x ^ 8) /
          6664649152000 := by
      unfold A B C z u v p q P Q d s selfAWC selfWRSixA
      ring
    rw [he]
    positivity

end HarmonicMap
