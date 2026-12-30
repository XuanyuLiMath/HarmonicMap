module

public import HarmonicMap.SixSphere.SelfWHTail
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Summing the angular-zero tail of the height projection

III.4A.4, `main.tex` lines 13879–13906. Sum the downward comparisons
at the odd output degrees starting with five. The summable round
energy controls the last even input in each truncation.
-/

open Filter Finset

public section

namespace HarmonicMap

/-- The angular-zero tail in (4A.2) pays for 32 times the mass at degree four. -/
theorem self_wh_tail_sum {c : ℝ} (hc : 4.97 ≤ c) (F Z : ℕ → ℝ)
    (hz : ∀ j, Z j = selfZonalC j * F (j + 1) + selfZonalLower j * F (j - 1))
    (hf : Summable (fun i => selfWRLambda (2 * i + 6) * F (2 * i + 6) ^ 2))
    {S : ℝ} (hs : HasSum (fun i => (2.5 * c * (selfWRLambda (2 * i + 5) - 14) - 26.25) *
      Z (2 * i + 5) ^ 2 + 7.5 * F (2 * i + 6) ^ 2) S) :
    32 * F 4 ^ 2 ≤ S := by
  let R := fun i : ℕ => 8 * ((2 * i + 4 : ℕ) : ℝ) * F (2 * i + 4) ^ 2
  let A := fun i : ℕ => (2.5 * c * (selfWRLambda (2 * i + 5) - 14) - 26.25) *
    Z (2 * i + 5) ^ 2 + 7.5 * F (2 * i + 6) ^ 2
  have hstep (i : ℕ) : R i - R (i + 1) ≤ A i := by
    have hi := self_wh_tail (2 * i + 5) (by omega) hc (F (2 * i + 4)) (F (2 * i + 6))
    have hZ : Z (2 * i + 5) = selfZonalLower (2 * i + 5) * F (2 * i + 4) +
        selfZonalC (2 * i + 5) * F (2 * i + 6) := by
      rw [hz, add_comm, show 2 * i + 5 - 1 = 2 * i + 4 by omega,
        show 2 * i + 5 + 1 = 2 * i + 6 by omega]
    rw [← hZ] at hi
    unfold R A
    rw [show 2 * (i + 1) + 4 = 2 * i + 6 by omega]
    push_cast at hi ⊢
    linarith only [hi]
  have ht := (hs.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).add hf.tendsto_atTop_zero
  rw [add_zero] at ht
  apply ge_of_tendsto ht
  refine Eventually.of_forall fun n => ?_
  have hb : R (n + 1) ≤ selfWRLambda (2 * n + 6) * F (2 * n + 6) ^ 2 := by
    unfold R selfWRLambda
    rw [show 2 * (n + 1) + 4 = 2 * n + 6 by omega]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    push_cast
    linarith only [Nat.cast_nonneg (α := ℝ) n, sq_nonneg (n : ℝ)]
  have hp : (∑ i ∈ range (n + 1), (R i - R (i + 1))) ≤ ∑ i ∈ range (n + 1), A i :=
    sum_le_sum fun i _ => hstep i
  rw [sum_range_sub', show R 0 = 32 * F 4 ^ 2 by norm_num [R]] at hp
  exact (sub_le_iff_le_add.mp hp).trans (add_le_add le_rfl hb)

end HarmonicMap
