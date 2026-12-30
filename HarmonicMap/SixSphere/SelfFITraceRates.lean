module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Trace bounds for the cubic coefficient

III.3D.1, `main.tex` lines 12905–12946, (FI3). Bound the constant
and linear terms separately, since the lower affine bound changes
sign on the spread interval.
-/

public section

namespace HarmonicMap

private theorem fi_trace_factor :
    0.248 ≤ 8 / Real.sqrt 6237 * Real.sqrt 6 ∧
      8 / Real.sqrt 6237 * Real.sqrt 6 ≤ 0.2482 := by
  constructor <;> apply le_of_sq_le_sq _ (by positivity) <;>
    rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)] <;>
    norm_num

/-- Bounds for the trace component after removal of the common factor √s. -/
theorem self_fi_trace_rates {v A T R : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 0.059)
    (ha : 1.0625 ≤ A) (ha' : A ≤ 1.081) (ht : 2.91 * v ≤ T) (ht' : T ≤ 3.85 * v)
    (hr : (A - 0.265) * (7 * v) ≤ R) (hr' : R ≤ (A + 0.265) * (7 * v)) :
    let m₀ := 0.38 - 99 / 128 * 12.9 * v
    let m₂ : ℝ := 4.5 - 99 / 128 * (38 / 13)
    let B := m₀ * A + (2 - m₂ / 6) * T - 2.660625 / 6 * R
    0.100 - 2.56 * v ≤ 8 / Real.sqrt 6237 * Real.sqrt 6 * B ∧
      8 / Real.sqrt 6237 * Real.sqrt 6 * B ≤ 0.102 - 1.67 * v := by
  intro m₀ m₂ B
  have hl : 0.40375 - 10.24 * v ≤ B := by
    unfold B m₀ m₂
    linarith only [hv, ha, ht, hr', mul_le_mul_of_nonneg_left ha' hv]
  have hu : B ≤ 0.41078 - 6.80 * v := by
    unfold B m₀ m₂
    linarith only [hv, ha', ht', hr, mul_le_mul_of_nonneg_left ha hv]
  obtain ⟨hc, hc'⟩ := fi_trace_factor
  have h₀ : 0 ≤ 8 / Real.sqrt 6237 * Real.sqrt 6 := by positivity
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hl h₀)
    linarith only [hv, hc, mul_le_mul_of_nonneg_right hc' hv]
  · have hn : 0 ≤ 0.41078 - 6.80 * v := by linarith only [hv']
    refine (mul_le_mul_of_nonneg_left hu h₀).trans ((mul_le_mul_of_nonneg_right hc' hn).trans ?_)
    linarith only [hv]

end HarmonicMap
