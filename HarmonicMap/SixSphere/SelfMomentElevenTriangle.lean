module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Norm of a linear combination of two strong directions

III.3E.6, `main.tex` lines 13469–13563. Keep the two norms
separate when estimating the three linear terms.
-/

open Finset

public section

namespace HarmonicMap

/-- Triangle inequality for two nonnegative scalar coefficients in the six strong coordinates. -/
theorem self_moment_eleven_triangle (b v : Fin 6 → ℝ) {a c : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) :
    Real.sqrt (∑ i, (a * b i + c * v i) ^ 2) ≤
      a * Real.sqrt (∑ i, b i ^ 2) + c * Real.sqrt (∑ i, v i ^ 2) := by
  have hb : 0 ≤ ∑ i, b i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hv : 0 ≤ ∑ i, v i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have he (i) : (a * b i + c * v i) ^ 2 =
      a ^ 2 * b i ^ 2 + 2 * a * c * (b i * v i) + c ^ 2 * v i ^ 2 := by ring
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  simp only [he, sum_add_distrib, ← mul_sum]
  rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hb, Real.sq_sqrt hv]
  linarith only [mul_le_mul_of_nonneg_left (Real.sum_mul_le_sqrt_mul_sqrt univ b v)
    (mul_nonneg ha hc)]

end HarmonicMap
