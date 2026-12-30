module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The scalar slice bound for (NE1)

III.1.18, `main.tex` lines 8715–8734. At degree five use the discrete
transverse degrees. From degree six on, the maximum over all real
values of the transverse parameter suffices.
-/

public section

namespace HarmonicMap

/-- The numerator in the rotation slice fraction is at most 18/65
of its denominator for every admissible transverse degree. -/
theorem self_rotation_polynomial {k m : ℕ} (hk : 5 ≤ k) (hm : m ≤ k) :
    let K := (k : ℝ)
    let r := K * (K + 4) - (m : ℝ) * (m + 4)
    r * (2 * K ^ 2 + K + 2 - r) ≤ 18 / 65 * K * (K - 1) * (2 * K + 3) * (2 * K + 1) := by
  rcases hk.eq_or_lt with h | h
  · subst k
    interval_cases m <;> norm_num
  intro K r
  have hk6 : 6 ≤ k := h
  have hK : 0 ≤ K - 6 := sub_nonneg.mpr (by unfold K; exact_mod_cast hk6)
  calc
    _ ≤ (2 * K ^ 2 + K + 2) ^ 2 / 4 := by
      linarith only [sq_nonneg (2 * K ^ 2 + K + 2 - 2 * r)]
    _ ≤ _ := by
      -- The quartic difference has nonnegative coefficients in K - 6.
      linarith only [hK, pow_nonneg hK 2, pow_nonneg hK 3, pow_nonneg hK 4]

end HarmonicMap
