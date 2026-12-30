module

public import Mathlib.Topology.Algebra.InfiniteSum.Real
import HarmonicMap.SixSphere.SelfWRChain
import Mathlib.Tactic.Linarith

/-!
# Elimination along the odd tridiagonal chain

III.4F.1, (WH4) of `main.tex`, lines 15622–15656. A lower bound
on the next pivot bounds the Schur complement. The finite chain
keeps the first pivot and uses the last diagonal entry in full.
-/

open Filter Finset

public section

namespace HarmonicMap

/-- The Schur complement after eliminating the next variable is at least `P`. -/
theorem self_wh_one_schur {D b P Q : ℝ} (hq : 0 < Q) (hb : b ^ 2 ≤ (D - P) * Q) :
    P + b ^ 2 / Q ≤ D := by
  exact (le_sub_iff_add_le'.mp ((div_le_iff₀ hq).mpr hb))

/-- The first pivot survives elimination on every finite truncation. -/
theorem self_wh_one_eliminate {D b P : ℕ → ℝ} (hp : ∀ i, 0 < P i)
    (hb : ∀ i, b i ^ 2 ≤ (D i - P i) * P (i + 1)) (x : ℕ → ℝ) (n : ℕ) :
    P 0 * x 0 ^ 2 + (∑ i ∈ range n, 2 * b i * x i * x (i + 1)) ≤
      ∑ i ∈ range (n + 1), D i * x i ^ 2 := by
  have hd (i : ℕ) := self_wh_one_schur (hp (i + 1)) (hb i)
  have h := self_wr_chain D b P x (fun i => hp (i + 1)) hd n
  have hs : 0 ≤ ∑ i ∈ range n, P (i + 1) * (x (i + 1) - b i / P (i + 1) * x i) ^ 2 :=
    sum_nonneg fun i _ => mul_nonneg (hp _).le (sq_nonneg _)
  have hn : P n ≤ D n :=
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (hp _).le)).trans (hd n)
  rw [sum_sub_distrib] at h
  rw [sum_range_succ]
  linarith only [h, hs, mul_le_mul_of_nonneg_right hn (sq_nonneg (x n))]

/-- Pass to the two convergent series, retaining the same first pivot. -/
theorem self_wh_one_infinite {D b P : ℕ → ℝ} (hp : ∀ i, 0 < P i)
    (hb : ∀ i, b i ^ 2 ≤ (D i - P i) * P (i + 1)) (x : ℕ → ℝ)
    (hs : Summable (fun i => 2 * b i * x i * x (i + 1)))
    (hd : Summable (fun i => D i * x i ^ 2)) :
    P 0 * x 0 ^ 2 + (∑' i, 2 * b i * x i * x (i + 1)) ≤ ∑' i, D i * x i ^ 2 := by
  exact le_of_tendsto_of_tendsto' (hs.hasSum.tendsto_sum_nat.const_add (P 0 * x 0 ^ 2))
    (hd.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) (self_wh_one_eliminate hp hb x)

end HarmonicMap
