module

public import HarmonicMap.Defs.SelfOdd
import Mathlib.Tactic.Linarith

/-!
# Odd angular columns of an odd round row

III.3B.3 and III.5B.2 of `main.tex`. Reserve angular degree
one and all odd degrees from five onward. The degree-three part
is not required in this comparison.
-/

open MeasureTheory Finset
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- The last-coordinate even projection pays for the linear column and the high odd tail. -/
theorem self_hr_row {T : 𝓛 →ₗᵢ[ℝ] 𝓛} {j : ℕ} (hj : Odd j)
    {p : ℕ → 𝓛} {v : 𝓛} (hr : ∑ i ∈ range (j + 1), p i = v)
    (hs : ∀ i, T (p i) = ((-1 : ℝ) ^ (j + i)) • p i)
    (hz : ∀ i, j < i → p i = 0) (ho : ∀ i k, i ≠ k → ⟪p i, p k⟫ = 0) :
    ‖p 1‖ ^ 2 + (∑ i ∈ range (j + 1), ‖p (2 * i + 5)‖ ^ 2) ≤
      ‖(2 : ℝ)⁻¹ • (v + T v)‖ ^ 2 := by
  have hv (i : ℕ) : ⟪p i, v⟫ = ‖p i‖ ^ 2 := by
    by_cases hi : i ≤ j
    · have hmem : i ∈ range (j + 1) := mem_range.mpr (Nat.lt_succ_of_le hi)
      rw [← hr, inner_sum, sum_eq_single_of_mem i hmem, real_inner_self_eq_norm_sq]
      exact fun k _ hki => ho i k hki.symm
    · simp [hz i (lt_of_not_ge hi)]
  let X := (2 : ℝ)⁻¹ • (v + T v)
  have hp (i : ℕ) (hi : Odd i) : ⟪p i, X⟫ = ‖p i‖ ^ 2 := by
    have h := T.inner_map_map (p i) v
    rw [hs i, pow_add, hj.neg_one_pow, hi.neg_one_pow, neg_mul_neg, one_mul,
      one_smul] at h
    dsimp only [X]
    rw [real_inner_smul_right, inner_add_right]
    linarith only [h, hv i]
  let Y := ∑ i ∈ range (j + 3), p (2 * i + 1)
  have hY : ‖Y‖ ^ 2 = ∑ i ∈ range (j + 3), ‖p (2 * i + 1)‖ ^ 2 := by
    unfold Y
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine sum_congr rfl fun i hi => ?_
    rw [inner_sum, sum_eq_single_of_mem i hi, real_inner_self_eq_norm_sq]
    exact fun k _ hki => ho _ _ (by omega)
  have hX : ⟪Y, X⟫ = ∑ i ∈ range (j + 3), ‖p (2 * i + 1)‖ ^ 2 := by
    unfold Y
    rw [sum_inner]
    exact sum_congr rfl fun i _ => hp (2 * i + 1) ⟨i, by omega⟩
  have hn := sq_nonneg ‖Y - X‖
  rw [norm_sub_sq_real, hY, hX, sum_range_succ', sum_range_succ'] at hn
  simp only [Nat.mul_succ, Nat.mul_zero, Nat.zero_add, Nat.add_assoc, Nat.reduceAdd] at hn
  change _ ≤ ‖X‖ ^ 2
  linarith only [hn, sq_nonneg ‖p 3‖]

end HarmonicMap
