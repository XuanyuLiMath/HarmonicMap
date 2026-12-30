module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.Linarith

/-!
# Summing the paired zonal coefficients

III.2D.3, `main.tex` lines 11662–11776. Each input square contributes
in its own degree and two degrees later. The delayed part is dominated
by the input series, so the shift preserves its sum.
-/

open Finset

public section

namespace HarmonicMap

/-- Sum the two-step identities after cancellation of the mixed coefficients.
The initial degrees account for the missing negative indices. -/
theorem self_zonal_series {F H Z A B C : ℕ → ℝ} {S V : ℝ}
    (hF : HasSum (fun i => F i ^ 2) S) (hZ : HasSum (fun i => Z i ^ 2) V)
    (h₀ : H 0 ^ 2 = (A 0 * F 0) ^ 2)
    (h₁ : H 1 ^ 2 + Z 0 ^ 2 = (A 1 * F 1) ^ 2 + (C 0 * F 1) ^ 2)
    (hpair : ∀ i, H (i + 2) ^ 2 + Z (i + 1) ^ 2 =
      (A (i + 2) ^ 2 + C (i + 1) ^ 2) * F (i + 2) ^ 2 +
        (B (i + 2) ^ 2 + C i ^ 2) * F i ^ 2)
    (hb : A 0 ^ 2 + B 2 ^ 2 + C 0 ^ 2 = 1)
    (hd : ∀ i, (A (i + 1) ^ 2 + C i ^ 2) + (B (i + 3) ^ 2 + C (i + 1) ^ 2) = 1) :
    HasSum (fun i => H i ^ 2) (S - V) := by
  let R := fun i : ℕ => (B (i + 2) ^ 2 + C i ^ 2) * F i ^ 2
  have hbase : F 0 ^ 2 - R 0 = H 0 ^ 2 := by
    unfold R
    linarith only [h₀, congrArg (· * F 0 ^ 2) hb]
  have hstep (i : ℕ) : F (i + 1) ^ 2 - R (i + 1) =
      (A (i + 1) ^ 2 + C i ^ 2) * F (i + 1) ^ 2 := by
    unfold R
    linarith only [congrArg (· * F (i + 1) ^ 2) (hd i)]
  have hone : F 1 ^ 2 - R 1 = H 1 ^ 2 + Z 0 ^ 2 := by
    rw [hstep 0, h₁, add_mul, mul_pow, mul_pow]
  have hle (i : ℕ) : R i ≤ F i ^ 2 := by
    rw [← sub_nonneg]
    cases i with
    | zero => rw [hbase]; exact sq_nonneg _
    | succ i =>
      rw [hstep i]
      exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hR := (Summable.of_nonneg_of_le
    (fun i => show 0 ≤ R i from
      mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)) hle hF.summable).hasSum
  have ht := (((hasSum_nat_add_iff' 2).mpr (hF.sub hR)).add hR).sub
    ((hasSum_nat_add_iff' 1).mpr hZ)
  apply (hasSum_nat_add_iff' 2).mp
  simp only [sum_range_succ, sum_range_zero, zero_add, hbase, hone] at ht ⊢
  have he : S - (∑' i, R i) - (H 0 ^ 2 + (H 1 ^ 2 + Z 0 ^ 2)) +
      (∑' i, R i) - (V - Z 0 ^ 2) = S - V - (H 0 ^ 2 + H 1 ^ 2) := by ring
  rw [he] at ht
  refine ht.congr_fun fun i => ?_
  rw [hstep (i + 1)]
  exact eq_sub_iff_add_eq.mpr (hpair i)

end HarmonicMap
