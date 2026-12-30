module

public import HarmonicMap.SixSphere.SelfMMMin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The first symmetric lower bound

III.7C.4 of `main.tex`. Use λ = 1 and keep the weak
charge β separate. The constant correction consumes at most 0.62g.
-/

public section

namespace HarmonicMap

/-- Inequality (FR1) with the fixed choice of λ. -/
theorem self_mm_fr_one {g p ν ξ ζ Y Z : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hν : 0 ≤ ν)
    (hν' : ν ≤ g / (4 + 112 * g)) (hν₀ : g / (112 * g + 29.2) ≤ ν)
    (hξ : 0 ≤ ξ) (hζ : ξ ≤ ζ) (hx : ξ ≤ g / (244 + 60 * g)) (hz : ζ ≤ g / (188 + 60 * g))
    (hμ : 17 * Y + 24 * Z ≤ 0.62) (β u t : ℝ) :
    let q := max (6.706 * p + 7.494 * p ^ 2) (8.582 * p + 0.684 * p ^ 2)
    let b := q / 14.2
    19.81 - 9.76 * b - 5 - 4 * β - u + 11.68 * (t - g) +
        (11.06 - 0.48 * b - (1626 - 492 * b) / (188 + 60 * g)) * g - (1032 - 330 * b) * ν ≤
      4 - 4 * β - u - g * (17 * Y + 24 * Z) + selfMIMin p ν ξ ζ + 11.68 * t := by
  intro q b
  have h := self_mm_min hp hp' hg hg' hν hν' hν₀ hξ hζ hx hz
  have he : (1626 - 492 * b) / (188 + 60 * g) * g =
      (1626 - 492 * b) * (g / (188 + 60 * g)) := by ring
  rw [sub_mul (11.06 - 0.48 * b), he]
  unfold b q
  linarith only [h, mul_le_mul_of_nonneg_left hμ hg]

end HarmonicMap
