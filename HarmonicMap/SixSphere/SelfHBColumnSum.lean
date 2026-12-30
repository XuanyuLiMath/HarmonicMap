module

public import HarmonicMap.SixSphere.SelfCylStartRate
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.NormNum

/-!
# Angular columns of the high even round energy

III.6A.1 of `main.tex`, (RE11). The angular columns partition each
round degree. Summing the nonnegative entries in the other order
separates the first three angular modes from the remaining energy.
-/

public section

namespace HarmonicMap

/-- Split the even energy above degree two into the first three columns and the tail. -/
theorem self_hb_column_sum {m : ℕ → ℕ → ℝ} {N : ℕ → ℝ}
    (hm : ∀ j i, 0 ≤ m j i) (hz : ∀ j i, j < i → m j i = 0)
    (hr : ∀ j, (∑ i ∈ Finset.range (j + 1), m j i) = N j)
    (hs : Summable (fun j => sphericalEigenvalue 6 (2 * j + 4) * N (2 * j + 4))) :
    let C := fun i => ∑' j : ℕ, sphericalEigenvalue 6 (2 * j + 4) * m (2 * j + 4) i
    Summable C ∧ C 0 + C 1 + C 2 + (∑' i, C (i + 3)) ≤
      ∑' j : ℕ, sphericalEigenvalue 6 (2 * j + 4) * N (2 * j + 4) := by
  intro C
  let F := fun j i => sphericalEigenvalue 6 (2 * j + 4) * m (2 * j + 4) i
  have hn (j i : ℕ) : 0 ≤ F j i :=
    mul_nonneg (le_trans (by norm_num) (self_cyl_lambda_even j)) (hm _ _)
  have hrow (j : ℕ) : HasSum (F j) (sphericalEigenvalue 6 (2 * j + 4) * N (2 * j + 4)) := by
    rw [← hr (2 * j + 4), Finset.mul_sum]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hij : 2 * j + 4 < i :=
      lt_of_not_ge fun h => hi (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    simp only [F, hz _ _ hij, mul_zero]
  have hF : Summable (Function.uncurry F) :=
    (summable_prod_of_nonneg (fun p => hn p.1 p.2)).mpr
      ⟨fun j => (hrow j).summable, hs.congr fun j => (hrow j).tsum_eq.symm⟩
  have hC : Summable C := hF.prod_symm.prod
  have ht : (∑' i, C i) = ∑' j : ℕ, sphericalEigenvalue 6 (2 * j + 4) * N (2 * j + 4) :=
    hF.tsum_comm.trans (tsum_congr fun j => (hrow j).tsum_eq)
  rw [← hC.sum_add_tsum_nat_add 3, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one] at ht
  exact ⟨hC, ht.le⟩

end HarmonicMap
