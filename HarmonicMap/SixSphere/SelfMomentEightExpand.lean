module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# Expansion of the leading terms in moment coordinates

III.3E.4, `main.tex` lines 13341–13371. Add one coordinate of
(M.7) to the corresponding quadratic in (M.2) and substitute
μ = v − .2b. Keep the terms in M and B together for (M.8).
-/

public section

namespace HarmonicMap

/-- The scalar coefficients and diagonal correction before the bounds in (M.8). -/
theorem self_moment_eight_expand (b v ρ o c M B m ℓ : ℝ) :
    let μ := v - 0.2 * b
    let t := 0.6 * b + 8 * v
    let d := -0.5 * b
    let A := 1.208 + 0.04 * 3.38 + 23 / 70 + (1 / 10 - 1.2 / 35) * ρ + 29.7 * c * o
    let D := 3.38 + 176 / 7 * ρ
    let E := (-0.4) * 3.38 - 23 / 14 + 13 / 14 * ρ + 336 * c * o
    (1.208 - 0.64 * m + 2.45 * ℓ) * b ^ 2 +
        (3.38 + 32.5 * m ^ 2 + 6.72 * ℓ) * μ ^ 2 - 23 / 14 * (μ * b) +
        (ρ * t * (22 * μ / 7 + 4 * b / 7) - 2 * t * M * μ + d * (ρ + M) * μ +
          c * (o * (42 * t - 9 * d) - B * (18 * t + 9 * d)) * b) =
      (A - 0.64 * m + 2.45 * ℓ) * b ^ 2 + D * v ^ 2 + E * b * v +
        (32.5 * m ^ 2 + 6.72 * ℓ) * μ ^ 2 +
        (0.34 * M * b ^ 2 + 1.5 * M * b * v - 16 * M * v ^ 2 -
          c * (6.3 * b + 144 * v) * B * b) := by
  dsimp only
  ring

end HarmonicMap
