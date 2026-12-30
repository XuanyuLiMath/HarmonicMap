module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Fin
import HarmonicMap.SixSphere.SelfMomentFourSquare
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The cubic matrix cost in the strong average estimate

III.4D.3, (4D.2) of `main.tex`. The completed matrix square is
nonnegative. Only the normalized trace of the linear coefficient
is replaced by its numerical bound.
-/

open Finset

public section

namespace HarmonicMap

/-- The trace-free part of the cubic cost and the uniform trace allowance. -/
theorem self_xo_cubic (C : Fin 6 → ℝ) (T : Fin 6 → Fin 6 → ℝ)
    (hc : |(∑ i, C i) / Real.sqrt 6| ≤ 0.102) :
    let X := ∑ i, (C i - (∑ j, C j) / 6) ^ 2
    (-(1 / (4 * 11.68))) * X - 0.102 ^ 2 / (4 * 11.68) ≤
      11.68 * (∑ i, ∑ j, T i j ^ 2) + ∑ i, C i * T i i := by
  intro X
  have ht := pow_le_pow_left₀ (abs_nonneg _) hc 2
  rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 6)] at ht
  have hs : 0 ≤ 11.68 * (∑ i, ∑ j, T i j ^ 2) + (∑ i, C i * T i i) +
      (∑ i, C i ^ 2) / 46.72 := by
    rw [← self_moment_four_square T C]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  rw [self_moment_four_trace C] at hs
  unfold X
  ring_nf at hs ⊢
  linarith only [ht, hs]

end HarmonicMap
