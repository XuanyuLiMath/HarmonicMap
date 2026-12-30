module

public import HarmonicMap.Defs.SelfEvenComm

/-!
# Off-diagonal mass in the strong commutator

III.3C.4, `main.tex` lines 12764–12806. In a symmetric matrix the
off-diagonal entries of one row occur again in the corresponding
column. The remaining rows therefore carry at least the same mass.
-/

open Finset

public section

namespace HarmonicMap

private theorem even_comm_strong_le (F : Fin 7 → Fin 6 → Fin 6 → ℝ) :
    (∑ i : Fin 6, ∑ j, ∑ k ∈ univ.erase j, F i.castSucc j k ^ 2) ≤ selfEvenOffSq F := by
  rw [selfEvenOffSq, Fin.sum_univ_castSucc (n := 6)]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)

/-- Each selected row and its transpose contribute twice the selected mass. -/
theorem self_even_comm_edges (F : Fin 7 → Fin 6 → Fin 6 → ℝ)
    (hs : ∀ r i j, F r i j = F r j i) :
    2 * (∑ i : Fin 6, ∑ j ∈ univ.erase i, F i.castSucc i j ^ 2) ≤ selfEvenOffSq F := by
  refine le_trans ?_ (even_comm_strong_le F)
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [two_mul, ← sum_erase_add univ
    (fun j => ∑ k ∈ univ.erase j, F i.castSucc j k ^ 2) (mem_univ i)]
  refine add_le_add (sum_le_sum fun j hj => ?_) le_rfl
  rw [hs i.castSucc i j]
  exact single_le_sum (f := fun k => F i.castSucc j k ^ 2) (fun _ _ => sq_nonneg _)
    (mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, mem_univ _⟩)

/-- When the diagonal vanishes, the selected rows and their complements
can be estimated using full row norms. -/
theorem self_even_comm_edges_zero (F : Fin 7 → Fin 6 → Fin 6 → ℝ)
    (hs : ∀ r i j, F r i j = F r j i) (h₀ : ∀ r i, F r i i = 0) :
    (∑ i : Fin 6, ∑ j ∈ univ.erase i, ∑ k, F i.castSucc j k ^ 2) ≤
      selfEvenOffSq F - (∑ i : Fin 6, ∑ j, F i.castSucc i j ^ 2) ∧
    2 * (∑ i : Fin 6, ∑ j, F i.castSucc i j ^ 2) ≤ selfEvenOffSq F := by
  have he (r j) : (∑ k ∈ univ.erase j, F r j k ^ 2) = ∑ k, F r j k ^ 2 := by
    rw [← sum_erase_add univ (fun k => F r j k ^ 2) (mem_univ j), h₀]
    simp
  constructor
  · apply le_sub_iff_add_le.mpr
    rw [← sum_add_distrib]
    refine le_trans (le_of_eq ?_) (even_comm_strong_le F)
    refine sum_congr rfl fun i _ => ?_
    simp only [he]
    exact sum_erase_add univ (fun j => ∑ k, F i.castSucc j k ^ 2) (mem_univ i)
  · simpa only [he] using self_even_comm_edges F hs

end HarmonicMap
