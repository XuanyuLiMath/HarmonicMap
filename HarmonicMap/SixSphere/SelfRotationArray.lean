module

public import HarmonicMap.SixSphere.SelfPairSum

/-!
# Normalizing the rotation coefficients

III.1.18, `main.tex` lines 8655–8680. The squared norm of any row
of a skew array is bounded by its upper-triangle mass. In particular
zero mass forces all the coefficients to vanish.
-/

open Finset

public section

namespace HarmonicMap

private theorem rotation_array_row {w : Fin 7 → Fin 7 → ℝ}
    (hw : ∀ i h, w i h = -w h i) (i : Fin 7) :
    (∑ h, w i h ^ 2) ≤ ∑ j, ∑ h ∈ Ioi j, w j h ^ 2 := by
  have hd (j) : w j j = 0 := by linarith only [hw j j]
  have hs : (∑ j, ∑ h, w j h ^ 2) = 2 * ∑ j, ∑ h ∈ Ioi j, w j h ^ 2 := by
    rw [self_pair_sum _ (by intro j; simp [hd])]
    simp only [mul_sum]
    refine sum_congr rfl fun j _ => sum_congr rfl fun h _ => ?_
    rw [hw h j, neg_sq, two_mul]
  have hr : (∑ h, w i h ^ 2) ≤ ∑ j ∈ univ.erase i, ∑ h, w j h ^ 2 := by
    rw [← add_sum_erase univ _ (mem_univ i), hd, zero_pow (by decide : 2 ≠ 0), zero_add]
    refine sum_le_sum fun j _ => ?_
    rw [hw i j, neg_sq]
    exact single_le_sum (f := fun h => w j h ^ 2) (fun h _ => sq_nonneg _) (mem_univ i)
  rw [← add_sum_erase univ _ (mem_univ i)] at hs
  linarith only [hr, hs]

/-- Normalization preserves skew symmetry and the vanishing last column.
The scaled coefficients recover the original array even at zero mass. -/
theorem self_rotation_array (w : Fin 7 → Fin 7 → ℝ)
    (hw : ∀ i h, w i h = -w h i) (hl : ∀ i, w i (Fin.last 6) = 0) :
    let A := ∑ i, ∑ h ∈ Ioi i, w i h ^ 2
    let b := fun i h => w i h / Real.sqrt A
    0 ≤ A ∧ (∀ i h, b i h = -b h i) ∧ (∀ i, b i (Fin.last 6) = 0) ∧
      (∑ i, ∑ h ∈ Ioi i, b i h ^ 2) ≤ 1 ∧ (∀ i, ∑ h, b i h ^ 2 ≤ 1) ∧
      (∀ i h, Real.sqrt A * b i h = w i h) ∧
      (0 < A → (∑ i, ∑ h ∈ Ioi i, b i h ^ 2) = 1) := by
  intro A b
  have hA : 0 ≤ A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hb (i h) : b i h = -b h i := by unfold b; rw [hw i h, neg_div]
  have hmass : (∑ i, ∑ h ∈ Ioi i, b i h ^ 2) = A / A := by
    simp only [b, div_pow, Real.sq_sqrt hA, ← sum_div]
    rfl
  have hle : (∑ i, ∑ h ∈ Ioi i, b i h ^ 2) ≤ 1 := by
    rw [hmass]
    rcases hA.eq_or_lt with hz | hp
    · rw [← hz, div_zero]
      exact zero_le_one
    · exact (div_self hp.ne').le
  refine ⟨hA, hb, fun i => by simp only [b, hl, zero_div], hle,
    fun i => (rotation_array_row hb i).trans hle, ?_, fun hp => hmass.trans (div_self hp.ne')⟩
  intro i h
  rcases hA.eq_or_lt with hz | hp
  · have he : w i h ^ 2 ≤ A :=
      (single_le_sum (f := fun j => w i j ^ 2) (fun j _ => sq_nonneg _)
        (mem_univ h)).trans (rotation_array_row hw i)
    have hw₀ := sq_eq_zero_iff.mp (le_antisymm (he.trans hz.ge) (sq_nonneg _))
    rw [← hz, Real.sqrt_zero, zero_mul, hw₀]
  · exact mul_div_cancel₀ _ (Real.sqrt_pos.mpr hp).ne'

end HarmonicMap
