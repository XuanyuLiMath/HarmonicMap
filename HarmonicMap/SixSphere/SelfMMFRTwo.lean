module

public import HarmonicMap.SixSphere.SelfMMFROne
public import HarmonicMap.SixSphere.SelfMMWeight
import Mathlib.Tactic.Linarith

/-!
# The quadratic symmetric lower bound

III.7C.4 of `main.tex`. The two rational estimates
are used together. Only nonnegative multiples of the rounding
remainders are discarded.
-/

public section

namespace HarmonicMap

/-- The passage from (FR1) to (FR2) for nonnegative y and R + L. -/
theorem self_mm_fr_two {g b y w u β t m : ℝ}
    (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hy : 0 ≤ y) (hw : 0 ≤ w) (ht : 14.4 * y + 9.6 * w ≤ 25.2)
    (hu : u ≤ 1.092 + (-0.1524 + 0.30875 * g) * y)
    (h : 19.81 - 9.76 * b - 5 - 4 * β - u + 11.68 * (t - g) +
      (11.06 - 0.48 * b - (1626 - 492 * b) / (188 + 60 * g)) * g -
      (1032 - 330 * b) * (g / (112 * g + 4 + (14.4 * y + 9.6 * w))) ≤ m) :
    10.828 - 7.24 * b + (1.302 - 0.369 * b) * y - 5 - 4 * β + (0.767 - 0.246 * b) * w +
      (0.956 + 2.594 * b - 0.309 * y) * g + (1.80 - 0.55 * b) * g ^ 2 + 11.68 * (t - g) ≤ m := by
  have ht₀ : 0 ≤ 14.4 * y + 9.6 * w := by linarith only [hy, hw]
  obtain ⟨h₁, h₂⟩ := self_mm_weight hg hg' ht₀ ht hb hb'
  linarith only [h₁, h₂, hu, h, hy, hw, mul_nonneg hg hy,
    mul_nonneg hb hy, mul_nonneg hb hw]

end HarmonicMap
