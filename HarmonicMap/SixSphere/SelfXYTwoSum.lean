module

public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Summation of the angular degree estimates in (XY2)

III.4C.1, `main.tex` lines 14628–14641. Degree zero uses the
lowering term from degree one. The higher degrees then use all
the raising terms and the lowering terms from degree two on.
-/

public section

namespace HarmonicMap

/-- The shifted bounds sum with only the nonnegative term B 0 left over. -/
theorem self_xy_two_sum (A B E X : ℕ → ℝ) (ha : ∀ i, 0 ≤ A i) (hb : ∀ i, 0 ≤ B i)
    (hx : ∀ i, 0 ≤ X i) (he : Summable E) (hz : X 0 ≤ B 1)
    (hs : ∀ i, X (i + 1) ≤ A i + B (i + 2)) (h : ∀ i, A i + B i ≤ 1.5 * E i) :
    (∑' i, X i) ≤ 1.5 * ∑' i, E i := by
  have se := he.mul_left 1.5
  have sa : Summable A := Summable.of_nonneg_of_le ha
    (fun i => (le_add_of_nonneg_right (hb i)).trans (h i)) se
  have sb : Summable B := Summable.of_nonneg_of_le hb
    (fun i => (le_add_of_nonneg_left (ha i)).trans (h i)) se
  have sb₁ := (summable_nat_add_iff 1).mpr sb
  have sb₂ := (summable_nat_add_iff 2).mpr sb
  have st : Summable (fun i => X (i + 1)) :=
    Summable.of_nonneg_of_le (fun i => hx _) hs (sa.add sb₂)
  have sx : Summable X := (summable_nat_add_iff 1).mp st
  have tail := st.tsum_le_tsum hs (sa.add sb₂)
  rw [sa.tsum_add sb₂] at tail
  have total := (sa.add sb).tsum_le_tsum h se
  rw [sa.tsum_add sb, tsum_mul_left] at total
  refine le_trans ?_ total
  rw [sx.tsum_eq_zero_add]
  refine (add_le_add hz tail).trans ?_
  rw [add_left_comm, sb.tsum_eq_zero_add, sb₁.tsum_eq_zero_add]
  exact add_le_add le_rfl (le_add_of_nonneg_left (hb 0))

end HarmonicMap
