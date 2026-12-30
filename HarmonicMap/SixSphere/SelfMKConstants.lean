module

public import HarmonicMap.Defs.SelfMG
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Bounds for the third and fifth mode coefficients

III.7C.2 of `main.tex`. Squaring the positive mixed coefficient
reduces the bounds for the Schur complement to rational comparisons.
-/

public section

namespace HarmonicMap

/-- Bounds on the diagonal, the mixed coefficient and the elimination cost in (ET2). -/
theorem self_mk_constants :
    26.30 < selfMGD ∧ selfMGD < 26.32 ∧
    37.50 < selfMGC ∧ selfMGC < 37.53 ∧
    53.34 < selfMGC ^ 2 / selfMGD ∧ selfMGC ^ 2 / selfMGD < 53.55 := by
  have hc : 0 ≤ selfMGC := by unfold selfMGC; positivity
  have hsq : selfMGC ^ 2 = 190.608 ^ 2 * (72 / 1859) := by
    unfold selfMGC
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 72 / 1859)]
  rw [← sq_lt_sq₀ (by norm_num : (0 : ℝ) ≤ 37.50) hc,
    ← sq_lt_sq₀ hc (by norm_num : (0 : ℝ) ≤ 37.53), hsq]
  norm_num [selfMGD]

end HarmonicMap
