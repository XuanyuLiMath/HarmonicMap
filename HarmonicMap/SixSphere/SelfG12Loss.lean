module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The degree-two loss in (J7)

III.1.20, `main.tex` lines 9199–9235. The two summands in the
numerator have ratio close to five at the lower endpoint for `θ`.
Weighted Cauchy with this ratio gives the affine majorant directly.
After clearing the denominator, the comparison in `H` is quadratic.
-/

public section

namespace HarmonicMap

private theorem g_twelve_weighted_square {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (23.3 * Real.sqrt x + 1.654 * Real.sqrt y) ^ 2 ≤
      6 / 5 * 23.3 ^ 2 * x + 6 * 1.654 ^ 2 * y := by
  linarith only [sq_nonneg (23.3 * Real.sqrt x - 5 * (1.654 * Real.sqrt y)),
    Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- The scalar and rotation costs for the pair of degrees two and four
leave at least `.11` of the degree-two coefficient in (J7). -/
theorem self_g_twelve_loss {H θ : ℝ} (hH : 0.5166 ≤ H) (hH' : H ≤ 0.580)
    (hθ : 0.135 ≤ θ) :
    let A := 23.3 * Real.sqrt (0.0621 + 0.149 * θ) +
      1.654 * Real.sqrt (0.441 * (1 + 2 * θ / 0.53 + 1.33 * (θ - 0.135)))
    0.11 + A ^ 2 / (4 * (12 * H + 5.39)) ≤
      7.00 - 10 * H + 6.08 * θ + 0.092169 * (4 / 11) * (1 - θ) - 0.518 * θ - 0.545 := by
  intro A
  have ht : 2 * θ / 0.53 = 200 / 53 * θ := by
    rw [div_eq_iff (by norm_num)]
    ring
  have hx : 0 ≤ 0.0621 + 0.149 * θ := by linarith only [hθ]
  have hy : 0 ≤ 0.441 * (1 + 2 * θ / 0.53 + 1.33 * (θ - 0.135)) := by
    rw [ht]
    linarith only [hθ]
  have hA : A ^ 2 ≤ 65 + 140 * (θ - 0.135) := by
    refine (g_twelve_weighted_square hx hy).trans ?_
    rw [ht]
    linarith only [hθ]
  have hp : 0 < 4 * (12 * H + 5.39) := by linarith only [hH]
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ hp]
  linarith only [hA, hH', hθ, mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hH'),
    mul_nonneg (sub_nonneg.mpr hH) (sub_nonneg.mpr hθ)]

end HarmonicMap
