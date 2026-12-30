module

public import HarmonicMap.SixSphere.SelfWHAdjacent
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.Linarith

/-!
# Summing adjacent weak interactions from degree three

III.4E.2, `main.tex` lines 15313–15333. After separating the first pair,
degree four occurs once in the tail and every higher degree occurs twice.
-/

public section

namespace HarmonicMap

/-- The adjacent terms of (WH2) starting at degree three fit the indicated budgets. -/
theorem self_wh_neighbor {X σ : ℝ} (hs : 0 ≤ σ) (hj : X ^ 2 ≤ 84.2 ^ 2 * σ)
    {M T : ℕ → ℝ} (hm : Summable (fun n => M n ^ 2)) (ht : Summable T)
    (ht3 : |T 3| ≤ Real.sqrt (7 / 30) * X * M 3 * M 4)
    (h : ∀ n, 4 ≤ n → |T n| ≤ 1 / 2 * X * M n * M (n + 1)) :
    |∑' i, T (i + 3)| ≤ (4.5 + 6.5 * σ) * M 3 ^ 2 + (27.5 + 34 * σ) * M 4 ^ 2 +
      (45 + 34 * σ) * (∑' i, M (i + 5) ^ 2) := by
  let c := 21.05 * Real.sqrt σ
  have s₄ := (summable_nat_add_iff 4).mpr hm
  have s₅ := (summable_nat_add_iff 5).mpr hm
  have st := (summable_nat_add_iff 4).mpr ht
  have he (i : ℕ) : |T (i + 4)| ≤ c * (M (i + 4) ^ 2 + M (i + 5) ^ 2) :=
    (h (i + 4) (by omega)).trans (self_wh_adjacent hs hj _ _)
  have sa : HasSum (fun i => c * (M (i + 4) ^ 2 + M (i + 5) ^ 2))
      (c * ((∑' i, M (i + 4) ^ 2) + ∑' i, M (i + 5) ^ 2)) :=
    (s₄.hasSum.add s₅.hasSum).mul_left c
  have hu : |∑' i, T (i + 4)| ≤ c * ((∑' i, M (i + 4) ^ 2) + ∑' i, M (i + 5) ^ 2) :=
    abs_le.mpr ⟨hasSum_le (fun i => (abs_le.mp (he i)).1) sa.neg st.hasSum,
      hasSum_le (fun i => (abs_le.mp (he i)).2) st.hasSum sa⟩
  have h₃ := ht3.trans (self_wh_adjacent_three hs hj _ _)
  have hsum : (∑' i, T (i + 3)) = T 3 + ∑' i, T (i + 4) :=
    ((summable_nat_add_iff 3).mpr ht).tsum_eq_zero_add
  have hm' : (∑' i, M (i + 4) ^ 2) = M 4 ^ 2 + ∑' i, M (i + 5) ^ 2 :=
    s₄.tsum_eq_zero_add
  rw [hsum]
  rw [hm'] at hu
  refine ((abs_add_le _ _).trans (add_le_add h₃ hu)).trans ?_
  obtain ⟨h₁, h₂⟩ := self_wh_adjacent_budget hs
  have htail : 0 ≤ ∑' i, M (i + 5) ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  unfold c
  linarith only [mul_le_mul_of_nonneg_right h₁ htail,
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (M 4))]

end HarmonicMap
