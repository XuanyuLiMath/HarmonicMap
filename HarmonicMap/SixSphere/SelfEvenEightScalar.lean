module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Scalar bounds for the even tail

III.3C.1, `main.tex` lines 12429–12469. After bounding the square root
by an affine function, each comparison follows from the chord bound
on the square of the parameter.
-/

public section

namespace HarmonicMap

/-- The two payments at degrees six and four in (RE8). -/
theorem self_even_eight_scalar {m : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243) :
    (9.5 + 63.3 * m) ^ 2 ≤ (67 + 27 * m) *
      (1.9 * (42 * 0.9045 + 5.5) - 6 - 9.86 + 66 * m - (65.4 + 36 * m)) ∧
    (11.885 + Real.sqrt (3.706 * (3.60 + 547 * m ^ 2))) ^ 2 ≤ (65.4 + 36 * m) *
      (1.9 * 10.5 - 6 - 8 / 15 * 9.86 + 36 * m - (4.95 + 20.5 * m)) := by
  have hsq : 0 ≤ m * (0.243 - m) := mul_nonneg hm (sub_nonneg.mpr hm')
  have hroot : Real.sqrt (3.706 * (3.60 + 547 * m ^ 2)) ≤ 3.653 + 32.44 * m := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    linarith only [hm, hsq]
  constructor
  · linarith only [hm, hsq]
  · refine (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl hroot) 2).trans ?_
    linarith only [hm, hsq]

end HarmonicMap
