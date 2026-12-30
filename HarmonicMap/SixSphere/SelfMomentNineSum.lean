module

public import HarmonicMap.Defs.SelfOdd
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Summing the adjacent pairing over the target coordinates

III.3E.5, `main.tex` lines 13373–13410. Cauchy–Schwarz combines
the coordinate estimates without increasing the coefficient in (M.9).
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- A uniform bound on the coordinate pairings gives the same bound for the two fields. -/
theorem self_moment_nine_sum (U V : Fin 7 → 𝓛) {A : Fin 7 → ℝ} {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ r, |A r| ≤ R * ‖U r‖ * ‖V r‖) :
    |∑ r, A r| ≤ R * Real.sqrt (selfOddMass U) * Real.sqrt (selfOddMass V) := by
  refine (abs_sum_le_sum_abs A univ).trans ((sum_le_sum fun r _ => h r).trans ?_)
  simp only [mul_assoc, ← mul_sum]
  exact mul_le_mul_of_nonneg_left
    (Real.sum_mul_le_sqrt_mul_sqrt univ (fun r => ‖U r‖) (fun r => ‖V r‖)) hR

/-- Cauchy–Schwarz for the sum of the seven real inner products in (M.9). -/
theorem self_moment_nine_inner (U V : Fin 7 → 𝓛) :
    |∑ r, ⟪U r, V r⟫| ≤ Real.sqrt (selfOddMass U) * Real.sqrt (selfOddMass V) := by
  simpa only [one_mul] using self_moment_nine_sum U V (A := fun r => ⟪U r, V r⟫)
    zero_le_one (fun r => by rw [one_mul]; exact abs_real_inner_le_norm _ _)

end HarmonicMap
