module

public import HarmonicMap.SixSphere.ThirdHarmonicScalar

/-!
# Counting each unordered pair once in III.1.11

Both (JW) and (EA) use a sum over distinct axes. The two oriented terms need
not coincide before addition.
-/

@[expose] public section

namespace HarmonicMap

/-- Remove the diagonal and combine the two orientations of each pair. -/
theorem self_pair_sum {n : ℕ} (g : Fin n → Fin n → ℝ) (hg : ∀ i, g i i = 0) :
    ∑ i, ∑ j, g i j = ∑ i, ∑ j ∈ Finset.Ioi i, (g i j + g j i) := by
  rw [Finset.sum_comm]
  have h := Finset.sum_sum_Ioi_add_eq_sum_sum_off_diag g
  rw [← show (∑ i, ∑ j ∈ Finset.Ioi i, (g j i + g i j)) =
      ∑ i, ∑ j ∈ Finset.Ioi i, (g i j + g j i) from
    Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => add_comm _ _, h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_compl_add_sum {i}, Finset.sum_singleton, hg, add_zero]

/-- Clear the normalization of the pair weights, including constant frames. -/
theorem self_pair_average_mul (x : Fin 7 → ℝ) (f : ℝ → ℝ → ℝ)
    (hf : ∀ a b, f a b = f b a) :
    spread x * pairAverage x f =
      ∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 / 49 * f (x i) (x j) := by
  have h := sum_sum_eq_pairAverage (x := x) f hf
  rw [self_pair_sum _ (by intro i; simp)] at h
  apply mul_left_cancel₀ (by norm_num : (98 : ℝ) ≠ 0)
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hf (x j) (x i)]
  ring

end HarmonicMap
