module

public import HarmonicMap.SixSphere.SelfMNExpand
public import HarmonicMap.SixSphere.SelfMNFinish
import Mathlib.Tactic.Linarith

/-!
# The combined symmetric quadratic in (FR6)

III.7C.4 of `main.tex`. The coefficient of b in the full quadratic
is nonpositive, so the upper bound on b gives a lower bound on the sum.
-/

public section

namespace HarmonicMap

/-- Nonnegativity of the quadratic in (FR6) for every admissible b. -/
theorem self_mn_quadratic {p g b : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hb : b ≤ 0.605 * p + 0.395 * p ^ 2) :
    let y := p ^ 2
    let h := 1 + 0.28 * p + 0.04 * y
    let δ := 0.05 + 0.19 * y
    let A := 3.998 - 7.24 * b + (0.922 - 0.369 * b) * y + 5.27 * max (p - 0.852) 0 +
      7.12 * h * δ - 0.70 * h ^ 2 * δ ^ 2
    let B := -3.644 + 2.594 * b + 0.271 * y + 7.12 * (h - 1) - 1.4 * h ^ 2 * δ
    let C := 1.822 - 0.55 * b - 0.70 * h ^ 2
    0 ≤ A + B * g + C * g ^ 2 := by
  dsimp only
  have hs : -7.24 - 0.369 * p ^ 2 + 2.594 * g - 0.55 * g ^ 2 ≤ 0 := by
    linarith only [hg', sq_nonneg p, sq_nonneg g]
  obtain ⟨hA, hB, hC⟩ := self_mn_expand hp hp'
  refine (self_mn_finish hp hp' hg hg').trans ?_
  linarith only [mul_le_mul_of_nonpos_right hb hs, hA, mul_le_mul_of_nonneg_right hB hg,
    mul_le_mul_of_nonneg_right hC (sq_nonneg g)]

end HarmonicMap
