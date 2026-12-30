module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The mixed quadratic chord in (G18)

III.1.26, `main.tex` lines 10189–10209. Replace each square by
its endpoint chord and bound the mixed term using r ≥ −.587.
-/

public section

namespace HarmonicMap

/-- The squared raising norm bound on a mixed component is at most
the affine function used in the adjacent cost. -/
theorem self_g_eighteen_chord {ℓ r : ℝ} (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10)
    (hr : -0.587 ≤ r) (hr' : r ≤ 0.587) :
    let κ := 12 * (9 / 22) * 0.30 / (2.16 + 21.182886 : ℝ)
    let m := 1 - ℓ
    let d := -m / 6 - (1 + κ) * r
    2 * 1.638 / 143 + (16 / 143 - 8 / 121) * (d ^ 2 + m ^ 2) / 2 +
      (8 / 143 - 8 / 121) * d * m ≤ 0.0472 + 0.0182 * (r + 0.587) := by
  intro κ m d
  norm_num [d, m, κ]
  linarith only [hl, hr', mul_nonneg hl (sub_nonneg.mpr hl'),
    mul_nonneg hl (sub_nonneg.mpr hr),
    mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')]

end HarmonicMap
