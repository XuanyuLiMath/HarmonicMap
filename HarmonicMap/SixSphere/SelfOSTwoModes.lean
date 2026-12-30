module

public import HarmonicMap.SixSphere.SelfOSCross
public import HarmonicMap.SixSphere.SelfXOCauchy
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The two odd radial directions

III.5F.4 of `main.tex`. The component of height times radius
perpendicular to twice height divided by radius has squared
norm 2/147. Keep three quarters of the projected coefficient.
-/

public section

namespace HarmonicMap

/-- Cost of the mixed projection in (5F.5). The variable X is the squared remainder. -/
theorem self_os_two_modes {p X m : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1)
    (hX : 0 ≤ X) (hm : m ^ 2 ≤ 2 / 147 * X) (b : ℝ) :
    let t := min 2.45 (3.52 - 2.14 * p)
    let u := 0.17 * p ^ 2 / (1 - 0.86 * p ^ 2)
    (0.8 + 0.75 * t) * u * b ^ 2 ≤ 1.5 * X + 0.8 * u * (b ^ 2 + X) +
      t * u * (21 / 2 * (2 / 7 * b + m) ^ 2) := by
  intro t u
  obtain ⟨ht, -, hu, -, hc⟩ := self_os_cross hp hp'
  change 1.38 ≤ t at ht
  change 0 ≤ u at hu
  change 6 / 49 * (t * u) ≤ (6 / 7 - 0.75) * (1.5 + 0.8 * u) at hc
  have ht₀ : 0 ≤ t := by linarith only [ht]
  have hx : 0 ≤ (6 / 7 - 0.75) * (t * u) * b ^ 2 :=
    mul_nonneg (mul_nonneg (by norm_num) (by positivity)) (sq_nonneg _)
  have hy : 0 ≤ (1.5 + 0.8 * u) * X := by positivity
  have hh : (6 * t * u * b * m) ^ 2 ≤
      4 * ((6 / 7 - 0.75) * (t * u) * b ^ 2) * ((1.5 + 0.8 * u) * X) := by
    linarith only [mul_le_mul_of_nonneg_left hm (sq_nonneg (t * u * b)),
      mul_le_mul_of_nonneg_right hc (show 0 ≤ t * u * b ^ 2 * X by positivity)]
  linarith only [self_xo_young hx hy hh, show 0 ≤ t * u * m ^ 2 by positivity]

end HarmonicMap
