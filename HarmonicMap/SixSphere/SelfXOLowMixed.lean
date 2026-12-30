module

public import HarmonicMap.SixSphere.SelfXOCauchy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Absorption of the radial remainder product

III.4D.3 of `main.tex`. Here I is the pairing of the even remainder
with the height times the odd mean. The part containing 38 v uses
the small even mass. The other part uses the height-weighted odd mass.
-/

public section

namespace HarmonicMap

/-- The first mixed term of (4D.1), with the two separate costs. -/
theorem self_xo_low_mixed {α m v R I F W O : ℝ}
    (hl : α ^ 2 ≤ 0.10) (hr : 0 ≤ R) (hm : (m - 38 * v) ^ 2 ≤ 30.5 * R)
    (hf : 0 ≤ F) (hf' : 36 * F < 0.147) (hw : 0 ≤ W) (ho : W ≤ O)
    (hi : I ^ 2 ≤ F * W) :
    0 ≤ 2 * α * m * I + 8 * v ^ 2 + 0.09 * O + 15.25 * α ^ 2 * R * F + 2 * W := by
  have hO := hw.trans ho
  have he : I ^ 2 ≤ (0.147 / 36) * O :=
    hi.trans (mul_le_mul (by linarith only [hf']) ho hw (by norm_num))
  have h₁ : 0 ≤ 8 * v ^ 2 + 2 * α * (38 * v) * I + 0.09 * O := by
    refine self_xo_young (by positivity) (by positivity) ?_
    have h := mul_le_mul hl he (sq_nonneg I) (by norm_num)
    linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg v),
      mul_nonneg (sq_nonneg v) hO]
  have h₂ : 0 ≤ 15.25 * α ^ 2 * R * F + 2 * α * (m - 38 * v) * I + 2 * W := by
    refine self_xo_young (by positivity) (by positivity) ?_
    have h := mul_le_mul hm hi (sq_nonneg I) (by positivity)
    linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg α)]
  linarith only [h₁, h₂]

end HarmonicMap
