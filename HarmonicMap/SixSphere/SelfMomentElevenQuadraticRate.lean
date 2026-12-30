module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity

/-!
# The quadratic coefficient in the moment estimate

III.3E.6, `main.tex` lines 13511–13565. Substitute the bound on T
in the combined linear contribution to angular degree two. Apply
weighted Cauchy–Schwarz to the two normalized moments for F₂ in (M.11).
-/

public section

namespace HarmonicMap

/-- The quadratic coefficient after including the mixed term of (M.2). -/
theorem self_moment_eleven_quadratic_rate {X V T m h : ℝ}
    (hx : 0 ≤ X) (hv : 0 ≤ V) (hm : 0 ≤ m) (hh : 0 ≤ h)
    (hn : 12 * X ^ 2 + 168 * V ^ 2 = 1) (ht : T ≤ 0.6 * X + 8 * V) :
    5.9 * m * X + (m * (7.43 * X + 5.5 * V) + 2.1 * m ^ 2 * T) + 0.069 +
        0.038 * m * (10 * T + 4.5 * X) + (8.25 * X + 80 * V) * m * h ≤
      0.069 + m * Real.sqrt ((13.73 + 1.26 * m + 8.25 * h) ^ 2 / 12 +
        (8.54 + 16.8 * m + 80 * h) ^ 2 / 168) := by
  let c := 13.73 + 1.26 * m + 8.25 * h
  let d := 8.54 + 16.8 * m + 80 * h
  have hp : 0 ≤ c * X + d * V := by unfold c d; positivity
  have hcs : c * X + d * V ≤ Real.sqrt (c ^ 2 / 12 + d ^ 2 / 168) := by
    apply (Real.le_sqrt hp (by positivity)).mpr
    calc
      _ ≤ (c ^ 2 / 12 + d ^ 2 / 168) * (12 * X ^ 2 + 168 * V ^ 2) := by
        linarith only [sq_nonneg (14 * c * V - d * X)]
      _ = _ := by rw [hn, mul_one]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left hcs hm))
  unfold c d
  linarith only [mul_nonneg hm hx,
    mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 2.1 * m ^ 2 + 0.38 * m)]

end HarmonicMap
