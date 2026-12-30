module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# Coefficients in the adjacent-degree identity

III.2B.3, `main.tex` lines 11090–11151. Work in one strong target
direction. The mean-zero height terms are retained until the angular
integral is taken.
-/

public section

namespace HarmonicMap

/-- The current, radial divergence and angular divergence leave only the stated
constant, linear and adjacent-degree contributions. -/
theorem self_adjacent_expand (t d D A y θ g Y G R Tr : ℝ) :
    let P := 3 * d - A
    let q := y - θ
    let J := g * Y - y * G
    let L := 2 * R - 5 * g * y
    let H := t * D * (G * (y - 2 * θ) + g * Y) + A * (g * (y - 2 * θ))
    let I := R - (y - g * θ) + q * (Tr - 5 * (g - 1))
    (-(-t * D * J + d * L)) - H + 2 * d * I - (8 * d - P) * θ =
      P * q + (10 * d - P) * θ * (g - 1) + (P - 8 * d) * q * (g - 1) +
        2 * d * q * Tr - 2 * t * D * q * G := by
  dsimp only
  ring

end HarmonicMap
