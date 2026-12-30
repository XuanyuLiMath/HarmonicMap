module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Fraction estimates for the trace and symmetric coefficients

III.7C.3–4 of `main.tex`. After clearing the positive denominators,
complete a square in g. The second remainder is bounded below by
the chord between the endpoints of the T interval.
-/

public section

namespace HarmonicMap

/-- The affine majorant for twice the weight ξ in (FI29). -/
theorem self_ml_xi {g ξ : ℝ} (hg : 0 ≤ g) (hx : ξ ≤ g / (244 + 60 * g)) :
    2 * ξ ≤ 0.00550 * g + 0.00110 := by
  refine (mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 2)).trans ?_
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (0.66 * g - 0.592)]

/-- The trace weight bound used after (FR1) on the symmetric part. -/
theorem self_ml_nu {g T : ℝ} (hg : 0 ≤ g) (ht : 0 ≤ T) (ht' : T ≤ 25.2) :
    1065 * (g / (112 * g + 4 + T)) ≤ 1.5 * g + 8.14 - 0.0825 * T := by
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  linarith only [sq_nonneg (336 * g - (147.32 + 7.74 * T)),
    mul_nonneg ht (sub_nonneg.mpr ht'), ht]

end HarmonicMap
