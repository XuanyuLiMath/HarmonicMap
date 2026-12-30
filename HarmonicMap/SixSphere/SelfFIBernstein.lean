module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Degree-four Bernstein certificate for the spread variable

III.3D.2, `main.tex` lines 13058–13074. The unnormalized weights
on a closed interval are nonnegative, and their common denominator
is positive even at either endpoint.
-/

public section

namespace HarmonicMap

/-- The quartic in m is nonnegative if its five Bernstein coefficients
on [L,R] are nonnegative. Positive binomial factors are included. -/
theorem self_fi_bernstein {A B C D E L R m : ℝ} (hl : L ≤ m) (hr : m < R)
    (h0 : 0 ≤ A + B * L + C * L ^ 2 + D * L ^ 3 + E * L ^ 4)
    (h1 : 0 ≤ 4 * A + B * (3 * L + R) + 2 * C * (L ^ 2 + L * R) +
      D * (L ^ 3 + 3 * L ^ 2 * R) + 4 * E * L ^ 3 * R)
    (h2 : 0 ≤ 6 * A + 3 * B * (L + R) + C * (L ^ 2 + 4 * L * R + R ^ 2) +
      3 * D * (L ^ 2 * R + L * R ^ 2) + 6 * E * L ^ 2 * R ^ 2)
    (h3 : 0 ≤ 4 * A + B * (L + 3 * R) + 2 * C * (R ^ 2 + L * R) +
      D * (R ^ 3 + 3 * L * R ^ 2) + 4 * E * L * R ^ 3)
    (h4 : 0 ≤ A + B * R + C * R ^ 2 + D * R ^ 3 + E * R ^ 4) :
    0 ≤ A + B * m + C * m ^ 2 + D * m ^ 3 + E * m ^ 4 := by
  let u := R - m
  let v := m - L
  have hu : 0 < u := sub_pos.mpr hr
  have hv : 0 ≤ v := sub_nonneg.mpr hl
  have hm : L * u + R * v = m * (u + v) := by unfold u v; ring
  have hi : 0 ≤
      (A + B * L + C * L ^ 2 + D * L ^ 3 + E * L ^ 4) * u ^ 4 +
      (4 * A + B * (3 * L + R) + 2 * C * (L ^ 2 + L * R) +
      D * (L ^ 3 + 3 * L ^ 2 * R) + 4 * E * L ^ 3 * R) * u ^ 3 * v +
      (6 * A + 3 * B * (L + R) + C * (L ^ 2 + 4 * L * R + R ^ 2) +
      3 * D * (L ^ 2 * R + L * R ^ 2) + 6 * E * L ^ 2 * R ^ 2) * u ^ 2 * v ^ 2 +
      (4 * A + B * (L + 3 * R) + 2 * C * (R ^ 2 + L * R) +
      D * (R ^ 3 + 3 * L * R ^ 2) + 4 * E * L * R ^ 3) * u * v ^ 3 +
      (A + B * R + C * R ^ 2 + D * R ^ 3 + E * R ^ 4) * v ^ 4 := by
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg h0 (by positivity)) (mul_nonneg (mul_nonneg h1 (by positivity)) hv))
      (mul_nonneg (mul_nonneg h2 (by positivity)) (by positivity)))
      (mul_nonneg (mul_nonneg h3 hu.le) (by positivity))) (mul_nonneg h4 (by positivity))
  have he : A * (u + v) ^ 4 + B * (L * u + R * v) * (u + v) ^ 3 +
      C * (L * u + R * v) ^ 2 * (u + v) ^ 2 + D * (L * u + R * v) ^ 3 * (u + v) +
      E * (L * u + R * v) ^ 4 =
      (A + B * L + C * L ^ 2 + D * L ^ 3 + E * L ^ 4) * u ^ 4 +
      (4 * A + B * (3 * L + R) + 2 * C * (L ^ 2 + L * R) +
      D * (L ^ 3 + 3 * L ^ 2 * R) + 4 * E * L ^ 3 * R) * u ^ 3 * v +
      (6 * A + 3 * B * (L + R) + C * (L ^ 2 + 4 * L * R + R ^ 2) +
      3 * D * (L ^ 2 * R + L * R ^ 2) + 6 * E * L ^ 2 * R ^ 2) * u ^ 2 * v ^ 2 +
      (4 * A + B * (L + 3 * R) + 2 * C * (R ^ 2 + L * R) +
      D * (R ^ 3 + 3 * L * R ^ 2) + 4 * E * L * R ^ 3) * u * v ^ 3 +
      (A + B * R + C * R ^ 2 + D * R ^ 3 + E * R ^ 4) * v ^ 4 := by
    ring
  rw [← he, hm] at hi
  apply nonneg_of_mul_nonneg_left _ (show 0 < (u + v) ^ 4 by positivity)
  exact hi.trans_eq (by ring)

end HarmonicMap
