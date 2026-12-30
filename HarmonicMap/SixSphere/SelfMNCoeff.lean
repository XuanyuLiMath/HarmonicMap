module

public import HarmonicMap.SixSphere.SelfMMFRTwo
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Substituting the fixed mean cost

III.7C.4 of `main.tex`. The exact choice of C puts
the fraction in (FR1) between the required rational bounds.
-/

public section

namespace HarmonicMap

/-- Specialize (FR2) to the weights used in the comparison. -/
theorem self_mn_coeff {p g l R hB ξ ζ Y Z : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hg : 0 ≤ g) (hg' : g ≤ 5 / 3)
    (hl : 0 ≤ l) (hl' : l ≤ 0.10) (hr : 0 ≤ R)
    (ht : 14.4 * p ^ 2 + 9.6 * (R + 10 * l) ≤ 25.2)
    (hB' : hB ≤ 1.007 - 0.35 * p ^ 2 + 0.085 * (10 * l))
    (hξ : 0 ≤ ξ) (hζ : ξ ≤ ζ) (hx : ξ ≤ g / (244 + 60 * g)) (hz : ζ ≤ g / (188 + 60 * g))
    (hμ : 17 * Y + 24 * Z ≤ 0.62) (β t : ℝ) :
    let w := R + 10 * l
    let C := 28 * g + 1 + 3.60 * p ^ 2 + 30 * (0.08 * w)
    let ν := g / (4 * C)
    let u := hB + 0.494 * p ^ 2 * Real.sqrt g
    let q := max (6.706 * p + 7.494 * p ^ 2) (8.582 * p + 0.684 * p ^ 2)
    let b := q / 14.2
    10.828 - 7.24 * b + (1.302 - 0.369 * b) * p ^ 2 - 5 - 4 * β + (0.767 - 0.246 * b) * w +
      (0.956 + 2.594 * b - 0.309 * p ^ 2) * g + (1.80 - 0.55 * b) * g ^ 2 + 11.68 * (t - g) ≤
      4 - 4 * β - u - g * (17 * Y + 24 * Z) + selfMIMin p ν ξ ζ + 11.68 * t := by
  intro w C ν u q b
  have hw : 0 ≤ w := by unfold w; positivity
  have hν : 0 ≤ ν := by unfold ν C; positivity
  have hν' : ν ≤ g / (4 + 112 * g) := by
    apply div_le_div_of_nonneg_left hg (by positivity)
    unfold C
    linarith only [hw, sq_nonneg p]
  have hν₀ : g / (112 * g + 29.2) ≤ ν := by
    apply div_le_div_of_nonneg_left hg (by unfold C; positivity)
    unfold C w
    linarith only [ht]
  have hu : u ≤ 1.092 + (-0.1524 + 0.30875 * g) * p ^ 2 := by
    have hs : Real.sqrt g ≤ 0.4 + 0.625 * g := by
      linarith only [sq_nonneg (Real.sqrt g - 0.8), Real.sq_sqrt hg]
    unfold u
    linarith only [hB', hl', mul_le_mul_of_nonneg_left hs (sq_nonneg p)]
  obtain ⟨-, -, hb, hb₁, hb₂, -⟩ := self_mm_b hp hp'
  have h := self_mm_fr_one hp hp' hg hg' hν hν' hν₀ hξ hζ hx hz hμ β u t
  refine self_mm_fr_two hg hg' hb (hb₁.trans (hb₂.trans hp')) (sq_nonneg p) hw ht hu ?_
  have he : ν = g / (112 * g + 4 + (14.4 * p ^ 2 + 9.6 * w)) := by
    unfold ν C
    congr 1
    ring
  rw [← he]
  exact h

end HarmonicMap
