module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Module

/-!
# Lower bounds for a sum of square roots from partial sums

`main.tex` lines 669–678.
-/

@[expose] public section

namespace HarmonicMap

/-- **Lower bounds from partial sums** (`main.tex` lines 670–678). If `0 ≤ z_0 ≤ z_1 ≤ ⋯`,
`0 = P_0 ≤ P_1 ≤ ⋯` and `P_i ≤ z_0 + ⋯ + z_{i-1}`, then
`∑ √(P_{i+1} - P_i) ≤ ∑ √z_i`. The increments of `P` need no ordering. -/
theorem sum_sqrt_sub_le_sum_sqrt {m : ℕ} {z P : ℕ → ℝ} (hz0 : ∀ i < m, 0 ≤ z i)
    (hz : ∀ i j, i ≤ j → j < m → z i ≤ z j) (hP0 : P 0 = 0) (hP : ∀ i < m, P i ≤ P (i + 1))
    (hle : ∀ i ≤ m, P i ≤ ∑ j ∈ Finset.range i, z j) :
    ∑ i ∈ Finset.range m, √(P (i + 1) - P i) ≤ ∑ i ∈ Finset.range m, √(z i) := by
  sorry

end HarmonicMap
