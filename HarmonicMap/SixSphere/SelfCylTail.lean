module

public import HarmonicMap.Defs.SelfCyl

/-!
# The angular mass above degree three

III.4E.2–3 of `main.tex`. In a round row of degree j the angular
components vanish above j. Removing the first four components thus
leaves zero mass for the first four rows.
-/

open MeasureTheory Finset

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔼)

/-- Nonnegativity and vanishing of the angular tail, including rows of zero mass. -/
theorem self_cyl_tail {P : ℕ → 𝓛} {p : ℕ → ℕ → 𝓛}
    (hr : ∀ j, (∑ i ∈ range (j + 1), ‖p j i‖ ^ 2) = ‖P j‖ ^ 2)
    (hz : ∀ j i, j < i → p j i = 0) :
    let M := fun j => ‖P j‖ ^ 2 -
      (‖p j 0‖ ^ 2 + ‖p j 1‖ ^ 2 + ‖p j 2‖ ^ 2 + ‖p j 3‖ ^ 2)
    ∀ j, 0 ≤ M j ∧ (j < 4 → M j = 0) ∧ (P j = 0 → (∀ i, p j i = 0) ∧ M j = 0) := by
  intro M j
  have ht : M j = (∑ i ∈ range (j + 1), ‖p j i‖ ^ 2) - ∑ i ∈ range 4, ‖p j i‖ ^ 2 := by
    rw [hr j, sum_range_succ, sum_range_succ, sum_range_succ, sum_range_one]
  have hout (i : ℕ) (hi : i ∉ range (j + 1)) : p j i = 0 :=
    hz j i (lt_of_not_ge fun h => hi (mem_range.mpr (Nat.lt_succ_of_le h)))
  have hsmall (hj : j < 4) : M j = 0 := by
    rw [ht]
    apply sub_eq_zero.mpr
    exact sum_subset (range_mono hj) fun i _ hi => by simp [hout i hi]
  refine ⟨?_, hsmall, ?_⟩
  · by_cases hj : j < 4
    · exact (hsmall hj).ge
    rw [ht]
    exact sub_nonneg.mpr (sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
      fun i _ _ => sq_nonneg _)
  · intro hP
    have hzero : (∑ i ∈ range (j + 1), ‖p j i‖ ^ 2) = 0 := by simp [hr j, hP]
    have hp (i : ℕ) : p j i = 0 := by
      by_cases hi : i ∈ range (j + 1)
      · have h := (sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg ‖p j k‖)).mp hzero i hi
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp h)
      · exact hout i hi
    exact ⟨hp, by simp [M, hP, hp]⟩

end HarmonicMap
