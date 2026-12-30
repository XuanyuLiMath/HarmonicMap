module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Combining the charges of the weak average

III.4C.4 of `main.tex`, (XY3a). Keep the signed displacement and
the two trace contributions separate when using (XY1) and (4C.6).
-/

public section

namespace HarmonicMap

/-- Summation of (4B.4), (WR5), (4C.6) and (XY1) after the radial comparison. -/
theorem self_xy_three_join {b v l R τ H E N Y J g F C x Z a P m i t k u D
    G u₁ u₂ u₃ u₄ u₅ u₆ A L T : ℝ}
    (hw : J - 2.625 * N + (15 + 15.375 - g) * E - F + C +
      l * (x - (Z + 70 * v ^ 2)) + a +
      (P - 0.31 * l * R - m - i - 9.5 * H - (10 * τ + 3.6 * R) * E + t - k - u) ≤ D)
    (hf : 0.405 * b ^ 2 + 39.8 * v ^ 2 + (18.57 - 2.17 * R) * H - G ≤
      J - u₁ + u₂ - u₃ - u₄ + u₅ - u₆)
    (hp : 0.005 * b ^ 2 + 31 * v ^ 2 + (7.324 - 2.17 * R) * H + 13.6 * (1 - τ) * E +
      (15.375 - g) * E - 0.13 * l ≤
      0.405 * b ^ 2 + 39.8 * v ^ 2 + (18.57 - 2.17 * R) * H + (15 + (15.375 - g)) * E -
      70 * l * v ^ 2 - 9.5 * H - (10 * τ + 3.6 * R) * E - A - 0.346 * Y)
    (hx : |T| ≤ L + 0.346 * Y + 2.15 * N) :
    0.005 * b ^ 2 + 31 * v ^ 2 + (7.324 - 2.17 * R) * H + 13.6 * (1 - τ) * E +
      (15.375 - g) * E - F - i + l * (x - Z - 0.31 * R - 0.13) + a +
      (C - m - G + t - k - u) + P - (2.625 + 2.15) * N - L + A ≤
      D - u₁ + u₂ - u₃ - u₄ + u₅ - u₆ + T := by
  linarith only [hw, hf, hp, (neg_le_abs T).trans hx]

end HarmonicMap
