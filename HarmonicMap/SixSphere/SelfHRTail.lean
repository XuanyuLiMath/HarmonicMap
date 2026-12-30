module

public import HarmonicMap.Defs.Harmonics
public import HarmonicMap.SixSphere.SelfCylReindex
import HarmonicMap.SixSphere.ReductionRows
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.NormNum

/-!
# High odd angular modes in the even reflection

III.3B.3 and III.5B.2 of `main.tex`. The derivative cost includes
the angular fifth mode in round degree five with its full eigenvalue.
-/

public section

namespace HarmonicMap

/-- The rates before the common factor 0.60 in (RE12). -/
theorem self_hr_tail {m : ℕ → ℕ → ℝ} {E : ℕ → ℝ}
    (hm : ∀ j i, 0 ≤ m j i) (hz : ∀ j i, j < 2 * i + 5 → m j i = 0)
    (ho : ∀ j i, m (2 * j) i = 0)
    (he : ∀ i, 0 ≤ E i) (h : ∀ i, E i ≤ ∑' j, sphericalEigenvalue 6 j * m j i) :
    let r := fun j => ∑ i ∈ Finset.range (j + 1), m j i
    let F := fun i => sphericalEigenvalue 6 (2 * i + 7) * r (2 * i + 7)
    Summable F → Summable E ∧ (∑' i, E i) ≤ 50 * r 5 + ∑' i, F i := by
  intro r F hs
  let C := fun j => sphericalEigenvalue 6 j * r j
  have hr (j : ℕ) : 0 ≤ r j := Finset.sum_nonneg fun i _ => hm j i
  have hlow (j : ℕ) (hj : j < 5) : r j = 0 :=
    Finset.sum_eq_zero fun i _ => hz j i (by omega)
  have hc (j : ℕ) : C (2 * j) = 0 := by simp only [C, r, ho, Finset.sum_const_zero, mul_zero]
  have hle (i : ℕ) : C (2 * i + 7) ≤ F i := le_rfl
  have sc : Summable C := by
    apply Summable.even_add_odd
    · simp only [hc, summable_zero]
    · apply (summable_nat_add_iff 3).mp
      refine (Summable.of_nonneg_of_le
        (fun i => mul_nonneg (eig6_nonneg _) (hr _)) hle hs).congr fun i => ?_
      rw [show 2 * (i + 3) + 1 = 2 * i + 7 by omega]
  let A := fun j i => sphericalEigenvalue 6 j * m j i
  have hrow (j : ℕ) : HasSum (A j) (C j) := by
    unfold C r
    rw [Finset.mul_sum]
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have hij := mt Finset.mem_range.mpr hi
    exact mul_eq_zero_of_right _ (hz j i (by omega))
  have sa : Summable (Function.uncurry A) :=
    (summable_prod_of_nonneg (fun p => mul_nonneg (eig6_nonneg p.1) (hm p.1 p.2))).mpr
      ⟨fun j => (hrow j).summable, sc.congr fun j => (hrow j).tsum_eq.symm⟩
  have se : Summable E := Summable.of_nonneg_of_le he h sa.prod_symm.prod
  refine ⟨se, (se.tsum_le_tsum h sa.prod_symm.prod).trans ?_⟩
  have ht : (∑' i, ∑' j, A j i) = ∑' j, C j :=
    sa.tsum_comm.trans (tsum_congr fun j => (hrow j).tsum_eq)
  refine ht.le.trans ((self_cyl_reindex_odd sc hs hc ?_ hle).trans ?_)
  · simp only [C, hlow 1 (by decide), mul_zero]
  · simp only [C, hlow 3 (by decide), mul_zero, zero_add,
      show sphericalEigenvalue 6 5 = 50 by norm_num [sphericalEigenvalue], le_refl]

end HarmonicMap
