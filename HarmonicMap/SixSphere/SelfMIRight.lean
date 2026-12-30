module

public import HarmonicMap.SixSphere.SelfMILines
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The high-height interval in (FI6)

III.7C.1 of `main.tex`. The three linear bounds give
one quadratic in the radius. Complete it at the unrestricted minimum.
-/

public section

namespace HarmonicMap

/-- The third bound for the symmetric potential. -/
theorem self_mi_right {r q ν ξ ζ : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 0.65)
    (hν : 0 ≤ ν) (hξ : 0 ≤ ξ) (hζ : ξ ≤ ζ) :
    let x := 1 - r ^ 2
    let A := 32.4 + 2337 * ν - 972 * ξ + 1258 * ζ
    17.67 - 1320 * ν - 886 * ξ - 936 * ζ - (29.795 + q) ^ 2 / (4 * A) ≤
      17.67 + 37.27 * r ^ 2 + 2.72 * r ^ 2 * x - (29.795 + q) * r - 9.887 * r ^ 3 -
      (3 * ν * selfLGSym x + 2 * ξ * selfLYLower x + ζ * selfLYUpper x) := by
  intro x A
  have ha : 0 < A := by unfold A; linarith only [hν, hξ, hζ]
  have hb : (29.795 + q) * r - A * r ^ 2 ≤ (29.795 + q) ^ 2 / (4 * A) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [sq_nonneg (2 * A * r - (29.795 + q))]
  obtain ⟨hp, hq, hs, h⟩ := self_mi_lines hr hr'
  have h₁ := mul_le_mul_of_nonneg_left hp hν
  have h₂ := mul_le_mul_of_nonneg_left hq hξ
  have h₃ := mul_le_mul_of_nonneg_left hs (hξ.trans hζ)
  unfold A x at *
  linarith only [hb, h₁, h₂, h₃, h, hξ]

end HarmonicMap
