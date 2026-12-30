module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# Mixed terms in the even average

III.4B.1, `main.tex` (WR5), lines 14195–14210. The norm bound for
the projection of rA gives a diagonal quadratic estimate. Applying
Young's inequality with weights 0.30 and 0.60 then pays for both
pairings with η using five times its squared norm.
-/

public section

namespace HarmonicMap

/-- The diagonal estimate for the squared norm of the projection of rA. -/
theorem self_wr_five_projected {U b Y : ℝ} (hU : 0 ≤ U)
    (hu : U ≤ 0.602 * |b| + 0.040 * |Y|) :
    U ^ 2 ≤ 0.38 * b ^ 2 + 0.04 * Y ^ 2 := by
  calc
    _ ≤ (0.602 * |b| + 0.040 * |Y|) ^ 2 := pow_le_pow_left₀ hU hu 2
    _ ≤ 0.38 * |b| ^ 2 + 0.04 * |Y| ^ 2 := by
      linarith only [sq_nonneg (2 * |b| - 3 * |Y|), sq_nonneg |b|, sq_nonneg |Y|]
    _ = _ := by rw [sq_abs, sq_abs]

/-- The two mixed terms in (WR5) with X equal to the norm of η. -/
theorem self_wr_five_mixed {h₀ U V b Y A B X : ℝ} (hh : 0 ≤ h₀) (hh' : h₀ ≤ 0.021)
    (hu : U ^ 2 ≤ 0.38 * b ^ 2 + 0.04 * Y ^ 2)
    (hv : V ^ 2 ≤ 0.07 * b ^ 2 + 0.215 * Y ^ 2)
    (hA : |A| ≤ U * X) (hB : |B| ≤ V * X) :
    2 * (1 - h₀) * A - 2 * B ≥ -(5 * X ^ 2 + 0.156 * b ^ 2 + 0.141 * Y ^ 2) := by
  have ha : |(1 - h₀) * A| ≤ U * X := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - h₀ by linarith only [hh'])]
    exact (mul_le_of_le_one_left (abs_nonneg A) (sub_le_self _ hh)).trans hA
  linarith only [(abs_le.mp ha).1, (abs_le.mp hB).2, hu, hv,
    sq_nonneg (0.30 * U - X), sq_nonneg (0.60 * V - X)]

end HarmonicMap
