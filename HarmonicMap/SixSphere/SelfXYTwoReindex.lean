module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# Reindexing the angular pairing in (XY2)

III.4C.1, `main.tex` lines 14622–14641. The first contribution
starts at degree two, so its first two terms are zero after shifting
to the output degree. The shift preserves its full sum.
-/

public section

namespace HarmonicMap

/-- Inserting two zeros in the first sequence preserves the summable upper bound. -/
theorem self_xy_two_reindex (A B E : ℕ → ℝ) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (he : Summable E) (h : ∀ i, A i + B i ≤ E i) :
    let F := fun n => (if 2 ≤ n then A (n - 2) else 0) + B n
    Summable F ∧ (∑' i, F i) ≤ ∑' i, E i := by
  intro F
  have sa : Summable A := Summable.of_nonneg_of_le ha
    (fun i => (le_add_of_nonneg_right (hb i)).trans (h i)) he
  have sb : Summable B := Summable.of_nonneg_of_le hb
    (fun i => (le_add_of_nonneg_left (ha i)).trans (h i)) he
  let G := fun n => if 2 ≤ n then A (n - 2) else 0
  have hg (n : ℕ) : G (n + 2) = A n := by simp [G]
  have hg₀ : G 0 = 0 := by simp [G]
  have hg₁ : G 1 = 0 := by simp [G]
  have sg : HasSum G (∑' i, A i) := by
    rw [← hasSum_nat_add_iff' 2]
    simp only [hg, Finset.sum_range_succ, Finset.sum_range_zero, hg₀, hg₁, zero_add, sub_zero]
    exact sa.hasSum
  have sf : HasSum F ((∑' i, A i) + ∑' i, B i) := sg.add sb.hasSum
  refine ⟨sf.summable, ?_⟩
  rw [sf.tsum_eq, ← sa.tsum_add sb]
  exact (sa.add sb).tsum_le_tsum h he

end HarmonicMap
