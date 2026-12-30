module

public import HarmonicMap.SixSphere.SelfMLFraction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific

/-!
# The two weighted terms between (FR1) and (FR2)

III.7C.4 of `main.tex`. Apply the affine bound for the trace weight,
then bound the quadratic left after clearing the other denominator
by its chord on the interval for g.
-/

public section

namespace HarmonicMap

/-- The upper bound on the trace charge and lower bound on the positive term in (FR1). -/
theorem self_mm_weight {g T b : ℝ} (hg : 0 ≤ g) (hg' : g ≤ 5 / 3) (hT : 0 ≤ T)
    (hT' : T ≤ 25.2) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    let ν := g / (112 * g + 4 + T)
    (1032 - 330 * b) * ν ≤ 7.889 - 2.52 * b + (1.454 - 0.464 * b) * g -
      (0.0799 - 0.0256 * b) * T ∧
    (11.06 - 0.48 * b - (1626 - 492 * b) / (188 + 60 * g)) * g ≥
      (2.41 + 2.13 * b) * g + (1.80 - 0.55 * b) * g ^ 2 := by
  intro ν
  constructor
  · have h : 1065 * ν ≤ 1.5 * g + 8.14 - 0.0825 * T := self_ml_nu hg hT hT'
    have hc : 0 ≤ 1032 - 330 * b := by linarith only [hb']
    linarith only [mul_le_mul_of_nonneg_left h hc, hg, hT, hb, mul_nonneg hb hg, mul_nonneg hb hT]
  · have hc : 0 ≤ 1.80 - 0.55 * b := by linarith only [hb']
    have h : (1626 - 492 * b) / (188 + 60 * g) ≤
        11.06 - 0.48 * b - (2.41 + 2.13 * b) - (1.80 - 0.55 * b) * g := by
      rw [div_le_iff₀ (by linarith only [hg] : 0 < 188 + 60 * g)]
      linarith only [mul_nonneg hc (mul_nonneg hg (sub_nonneg.mpr hg')), hg, hb,
        mul_nonneg hb hg]
    linarith only [mul_le_mul_of_nonneg_right h hg]

end HarmonicMap
