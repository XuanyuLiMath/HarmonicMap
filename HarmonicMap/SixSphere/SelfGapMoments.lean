module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Height moments for the two weighted gaps

III.2D.1, `main.tex` lines 11588–11620. Ratios of adjacent moments
give the means of the squared radius and its reciprocal in (2D.2) and (Ax).
-/

open MeasureTheory

public section

namespace HarmonicMap

/-- The four unnormalized interval moments for the weights in (2D.2) and (Ax). -/
theorem self_gap_moments :
    let I := fun k : ℕ => ∫ t in (-1 : ℝ)..1, t ^ 2 * (1 - t ^ 2) ^ k
    I 0 = 2 / 3 ∧ I 1 = 4 / 15 ∧ I 2 = 16 / 105 ∧ I 3 = 32 / 315 := by
  let J := fun m k : ℕ => ∫ t in (-1 : ℝ)..1, t ^ m * (1 - t ^ 2) ^ k
  have hi (m k : ℕ) :
      IntervalIntegrable (fun t : ℝ => t ^ m * (1 - t ^ 2) ^ k) volume (-1) 1 :=
    ((continuous_id.pow m).mul
      ((continuous_const.sub (continuous_id.pow 2)).pow k)).intervalIntegrable _ _
  have step (m k : ℕ) : J m (k + 1) = J m k - J (m + 2) k := by
    unfold J
    rw [← intervalIntegral.integral_sub (hi m k) (hi (m + 2) k)]
    apply intervalIntegral.integral_congr
    intro t _
    dsimp only
    rw [pow_succ _ k, pow_add _ m]
    ring
  change J 2 0 = _ ∧ J 2 1 = _ ∧ J 2 2 = _ ∧ J 2 3 = _
  rw [step 2 2, step 2 1, step 4 1, step 2 0, step 4 0, step 6 0]
  norm_num [J, integral_pow]

end HarmonicMap
