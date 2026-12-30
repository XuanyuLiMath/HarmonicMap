module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

/-!
# Coefficient matrix of the zonal quadratic paired with a cubic

III.3E.6, `main.tex` lines 13469–13484. The first matrix
index is a target row. The second indexes the normalized cubic
profiles in the six strong directions.
-/

open Finset

public section

namespace HarmonicMap

/-- Collect the two skew sums and the scalar sum after contracting the even input. -/
theorem self_moment_eleven_coeff (t q b : Fin 6 → ℝ) (w : Fin 6 → Fin 6 → ℝ) (c β : ℝ) :
    let x := fun i => β * b i
    let p := ∑ i, t i * x i
    let G := fun r i => (if r = i then -10 * p else 0) + 10 * t r * x i + x r * q i
    β * (∑ i, (-10 * (∑ j, t j * (c * b j * w i i - c * b i * w j i)) +
      q i * ∑ j, c * b j * w j i)) =
        c * ∑ r, ∑ i, G r i * w r i := by
  intro x p G
  rw [sum_comm (f := fun r i => G r i * w r i), mul_sum, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have hp : p = ∑ j, t j * (β * b j) := rfl
  simp only [G, add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq',
    mem_univ, ite_true]
  simp only [hp, mul_sum, sum_mul, x, mul_add]
  simp only [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  ring

end HarmonicMap
