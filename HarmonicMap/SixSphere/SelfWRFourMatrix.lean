module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring

/-!
# The simultaneous quadratic form in (W4b)

III.4B.5, `main.tex` lines 14382–14425. Completing the squares in
h and η leaves the determinant bound as the coefficient of e².
-/

public section

namespace HarmonicMap

/-- A positive leading block and the determinant inequality imply (W4b). -/
theorem self_wr_four_matrix (h e η a b c d : ℝ) (hp : 0 < 108 - a ^ 2)
    (hd : 8 * b ^ 2 + 13.5 * c ^ 2 + 2 * a * b * c ≤ d * (108 - a ^ 2)) :
    0 ≤ 13.5 * h ^ 2 + d * e ^ 2 + 8 * η ^ 2 + 2 * h * (a * η - b * e) + 2 * c * e * η := by
  have hk : (0 : ℝ) < 13.5 := by norm_num
  apply (mul_le_mul_iff_right₀ (mul_pos hp hk)).mp
  rw [mul_zero]
  calc
    0 ≤ (108 - a ^ 2) * (13.5 * h + a * η - b * e) ^ 2 +
        ((108 - a ^ 2) * η + (a * b + 13.5 * c) * e) ^ 2 +
        13.5 * e ^ 2 * (d * (108 - a ^ 2) - (8 * b ^ 2 + 13.5 * c ^ 2 + 2 * a * b * c)) :=
      add_nonneg (add_nonneg (mul_nonneg hp.le (sq_nonneg _)) (sq_nonneg _))
        (mul_nonneg (mul_nonneg hk.le (sq_nonneg _)) (sub_nonneg.mpr hd))
    _ = _ := by ring

end HarmonicMap
