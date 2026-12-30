module

public import HarmonicMap.Defs.CurrentOperator
import HarmonicMap.Sphere.CurrentOperator
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-!
# The trace pairing against high angular modes

III.5B.2 of `main.tex`. The test has vanishing projections below degree four,
so the trace estimate is needed only from degree four onward.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

/-- Sum the high-degree trace bounds by Parseval and Cauchy–Schwarz. -/
theorem self_ht_trace_pair (C T : 𝓛)
    (hT : ∀ n < 4, (sphericalHarmonic 5 n).starProjection T = 0)
    {F : ℕ → ℝ} (hs : Summable F) (hn : ∀ i, 0 ≤ F i)
    (hC : ∀ n, 4 ≤ n → ‖(sphericalHarmonic 5 n).starProjection C‖ ^ 2 ≤ 1.25 * F n) :
    ⟪C, T⟫ ^ 2 ≤ 1.25 * (∑' n, F n) * ‖T‖ ^ 2 := by
  have hp := hasSum_inner_starProjection (d := 5) C T
  have hf : HasSum (fun n => 1.25 * F n) (1.25 * ∑' n, F n) := hs.hasSum.mul_left _
  have ht : HasSum (fun n => ‖(sphericalHarmonic 5 n).starProjection T‖ ^ 2) (‖T‖ ^ 2) := by
    simpa only [real_inner_self_eq_norm_sq] using hasSum_inner_starProjection (d := 5) T T
  refine le_of_tendsto_of_tendsto' (hp.tendsto_sum_nat.pow 2)
    (hf.tendsto_sum_nat.mul ht.tendsto_sum_nat) fun n => ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.range n)
    (fun i _ => mul_nonneg (by norm_num) (hn i)) (fun _ _ => sq_nonneg _) fun i _ => ?_
  rcases lt_or_ge i 4 with hi | hi
  · simp [hT i hi]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (hC i hi) (sq_nonneg _))
    rw [← sq_abs, ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

end HarmonicMap
