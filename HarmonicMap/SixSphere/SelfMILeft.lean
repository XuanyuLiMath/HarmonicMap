module

public import HarmonicMap.SixSphere.SelfMISlope
public import HarmonicMap.SixSphere.SelfMIChord
import Mathlib.Tactic.Linarith

/-!
# The lower two endpoint estimates

III.7C.1 of `main.tex`. On the first interval, use both
endpoint inequalities with the same interpolation parameter.
-/

public section

namespace HarmonicMap

/-- The minimum of the first two expressions of (FI6) on the low-height interval. -/
theorem self_mi_left {r q ν ξ ζ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hx : 1 - r ^ 2 ≤ 0.58) (hq : 0 ≤ q) (hν : 0 ≤ ν) (hξ : 0 ≤ ξ) (hζ : ξ ≤ ζ) :
    let x := 1 - r ^ 2
    let H₁ := 15.25 - q - 702 * ν - 778 * ξ - 481 * ζ
    let H₂ := 11.94 - 0.71 * q - 339 * ν - 1104 * ξ - 408 * ζ
    min H₁ H₂ ≤
      17.67 + 37.27 * r ^ 2 + 2.72 * r ^ 2 * x - (29.795 + q) * r - 9.887 * r ^ 3 -
      (3 * ν * selfLGSym x + 2 * ξ * selfLYLower x + ζ * selfLYUpper x) := by
  intro x H₁ H₂
  have hx' : 0 ≤ x := by unfold x; linarith only [hr', mul_le_mul_of_nonneg_left hr' hr]
  let t := 50 * x / 29
  have ht : 0 ≤ t := by unfold t; linarith only [hx']
  have ht' : 0 ≤ 1 - t := by unfold t x; linarith only [hx]
  have h₁ := mul_le_mul_of_nonneg_left (min_le_left H₁ H₂) ht'
  have h₂ := mul_le_mul_of_nonneg_left (min_le_right H₁ H₂) ht
  obtain h₃ := self_mi_chord hx' hx hν hξ hζ
  unfold H₁ H₂ t x at *
  linarith only [h₁, h₂, h₃, self_mi_slope hq hr hr', hx']

end HarmonicMap
