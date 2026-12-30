module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Averaging the diagonal weights at equal axes

For the use of (J3) in `main.tex` III.1.15, average within each class
of equal axes. The linear terms are unchanged, while the decrease in
the weighted quadratic terms is a sum of squared deviations.
-/

open Finset

public section

namespace HarmonicMap

/-- Averaging resolves ties while preserving the ordering, the pointwise
constraints and all linear sums whose coefficients depend only on the axis. -/
theorem self_tie_average {x p : Fin 7 → ℝ}
    (hmono : ∀ i j, x j < x i → p i ≤ p j) (hp : ∀ i, 0 ≤ p i)
    (hp' : ∀ i, p i ≤ 0.22) (hp0 : ∀ i, 1 < x i → p i = 0) :
    let F := fun i => Finset.univ.filter fun j => x j = x i
    let v := fun i => (∑ j ∈ F i, p j) / ((F i).card : ℝ)
    (∀ i j, x j ≤ x i → v i ≤ v j) ∧
      (∀ i, 0 ≤ v i) ∧ (∀ i, v i ≤ 0.22) ∧ (∀ i, 1 < x i → v i = 0) ∧
      (∀ f : ℝ → ℝ, ∑ i, f (x i) * v i = ∑ i, f (x i) * p i) ∧
      (∀ f : ℝ → ℝ, (∀ i, 0 ≤ f (x i)) →
        ∑ i, f (x i) * v i ^ 2 ≤ ∑ i, f (x i) * p i ^ 2) := by
  intro F v
  have hcard (i) : 0 < ((F i).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, rfl⟩⟩)
  have he {i j} (h : x i = x j) : v i = v j := by simp only [v, F, h]
  have hlo (i) (c : ℝ) (h : ∀ j ∈ F i, c ≤ p j) : c ≤ v i := by
    apply (le_div_iff₀ (hcard i)).mpr
    simpa only [sum_const, nsmul_eq_mul, mul_comm] using sum_le_sum h
  have hhi (i) (c : ℝ) (h : ∀ j ∈ F i, p j ≤ c) : v i ≤ c := by
    apply (div_le_iff₀ (hcard i)).mpr
    simpa only [sum_const, nsmul_eq_mul, mul_comm] using sum_le_sum h
  have hsum (w : Fin 7 → ℝ) (hw : ∀ i j, x i = x j → w i = w j) :
      ∑ i, w i * v i = ∑ i, w i * p i := by
    have hm : ∀ i ∈ univ, x i ∈ univ.image x := fun i hi => mem_image_of_mem x hi
    refine (sum_fiberwise_of_maps_to hm _).symm.trans
      (Eq.trans ?_ (sum_fiberwise_of_maps_to hm _))
    refine sum_congr rfl fun a ha => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.mp ha
    change ∑ j ∈ F i, w j * v j = ∑ j ∈ F i, w j * p j
    calc
      _ = ∑ _j ∈ F i, w i * v i := by
        refine sum_congr rfl fun j hj => ?_
        have hji := (mem_filter.mp hj).2
        rw [hw j i hji, he hji]
      _ = w i * ∑ j ∈ F i, p j := by
        rw [sum_const, nsmul_eq_mul, mul_left_comm]
        exact congrArg (w i * ·) (mul_div_cancel₀ _ (hcard i).ne')
      _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun j hj => by rw [hw j i (mem_filter.mp hj).2]
  refine ⟨?_, fun i => hlo i 0 (fun j _ => hp j), fun i => hhi i 0.22 (fun j _ => hp' j),
    ?_, fun f => hsum (fun i => f (x i)) (fun _ _ h => congrArg f h), ?_⟩
  · intro i j hij
    rcases hij.eq_or_lt with h | h
    · exact (he h).ge
    refine hhi i _ fun a ha => hlo j _ fun b hb => hmono a b ?_
    rw [(mem_filter.mp hb).2, (mem_filter.mp ha).2]
    exact h
  · intro i hi
    have hz : ∑ j ∈ F i, p j = 0 := sum_eq_zero fun j hj =>
      hp0 j (by rw [(mem_filter.mp hj).2]; exact hi)
    unfold v
    rw [hz, zero_div]
  · intro f hf
    let w := fun i => f (x i) * v i
    have hw := hsum w fun i j h => by unfold w; rw [h, he h]
    have hsq (i) : f (x i) * p i ^ 2 = f (x i) * v i ^ 2 +
        2 * (w i * p i - w i * v i) + f (x i) * (p i - v i) ^ 2 := by
      unfold w
      ring
    simp only [hsq, sum_add_distrib, ← mul_sum, sum_sub_distrib, hw, sub_self,
      mul_zero, add_zero]
    exact le_add_of_nonneg_right (sum_nonneg fun i _ => mul_nonneg (hf i) (sq_nonneg _))

end HarmonicMap
