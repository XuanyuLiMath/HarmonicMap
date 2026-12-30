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

/-- The profiles of the two vectors in d₁, including their radial divergences. -/
theorem self_adjacent_profiles (x b v : ℝ) :
    let d := (8 + 1.5 * x) * b + 8 * v
    let D := (13 + 6 * x) * b + 16 * v
    D = 2 * d - 2 * (1 - x) * (1.5 * b) ∧
      3 * d - ((1 - 7 * x) * D + 2 * x * (1 - x) * (6 * b)) =
        (11 + 77.5 * x + 54 * x ^ 2) * b + (8 + 112 * x) * v := by
  dsimp only
  constructor <;> ring

/-- Adding the length identity to the current gives the linear and adjacent parts
of (AF), after dropping the height with zero angular average. -/
theorem self_adjacent_constraint (M L d P E q θ g N : ℝ) (hu : g - 1 + N / 2 = 0) :
    let J := E - 10 * d + P - M + L
    M * (q + θ) * g - L * θ * g - (M - L) * θ +
        (P * q + (10 * d - P) * θ * (g - 1) + (P - 8 * d) * q * (g - 1)) =
      (M + P) * q + E * θ * (g - 1) + 1 / 2 * θ * J * N +
        (M + P - 8 * d) * q * (g - 1) := by
  intro J
  calc
    _ = (M + P) * q + E * θ * (g - 1) + 1 / 2 * θ * J * N +
        (M + P - 8 * d) * q * (g - 1) - θ * J * (g - 1 + N / 2) := by
      unfold J
      ring
    _ = _ := by rw [hu, mul_zero, sub_zero]

end HarmonicMap
