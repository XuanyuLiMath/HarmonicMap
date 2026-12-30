module

public import HarmonicMap.SixSphere.SelfAWTwoPrice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Using the strong terms at angular degree two

III.4C.3 of `main.tex`, (AW2) and (4C.7). Complete the square with
the two parts of the first angular mode and both parities of the
degree-three lowering field, with their separate radial weights.
-/

public section

namespace HarmonicMap

private theorem aw_two_lowering (p y : ℝ) :
    Real.sqrt 3 * p * y ≤ 11 * y ^ 2 + 3 / 44 * p ^ 2 := by
  have h : (Real.sqrt 3 * p) ^ 2 = 3 * p ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  linarith only [h, sq_nonneg (22 * y - Real.sqrt 3 * p)]

private theorem aw_two_complete (S R Q T x y v w r : ℝ) (hr : 0 ≤ r) :
    r * x * S + r * y * R + Real.sqrt 3 * r * (v * Q + w * T) ≤
      1.30 * r * S ^ 2 + 5 * R ^ 2 + 11 * (Q ^ 2 + T ^ 2) +
        r * (x ^ 2 / 5.2 + r / 20 * y ^ 2 + 3 * r / 44 * (v ^ 2 + w ^ 2)) := by
  rw [show x ^ 2 / (5.2 : ℝ) = x ^ 2 * 5 / 26 by ring]
  linarith only [mul_nonneg hr (sq_nonneg (2.6 * S - x)), sq_nonneg (10 * R - r * y),
    aw_two_lowering (r * v) Q, aw_two_lowering (r * w) T]

/-- The degree-two interaction after the factors 1/2 and √3/2 have been inserted. -/
theorem self_aw_two_strong (b Y α z u w S R Q T : ℝ) (hz : z ^ 2 ≤ 1) :
    let x := z ^ 2
    let r := Real.sqrt (1 - x)
    let M := selfWRSixR b Y
    let l := α ^ 2
    let c := |selfAWC (-1) b Y x|
    let d := |selfAWC 7 b Y x|
    let a := |α * z * selfAWU (-1) x|
    let e := |α * z * selfAWU 7 x|
    let qE := (31 - 20 * x + 18 * x ^ 2 - 6.5 * x ^ 3) * M + (395 - 76.5 * x) * l * x
    let qO := (70 - 47 * x + 29 * x ^ 2 - 6 * x ^ 3) * M + (417 - 134.5 * x) * l * x
    r * (a * u + c * w) * S + r * (c * u + a * w) * R +
        Real.sqrt 3 * r * ((d * u + e * w) * Q + (e * u + d * w) * T) ≤
      1.30 * r * S ^ 2 + 5 * R ^ 2 + 11 * (Q ^ 2 + T ^ 2) + r * (qE * u ^ 2 + qO * w ^ 2) := by
  intro x r M l c d a e qE qO
  exact (aw_two_complete S R Q T _ _ _ _ r (Real.sqrt_nonneg _)).trans
    (add_le_add le_rfl (self_aw_two_price b Y α z u w hz))

end HarmonicMap
