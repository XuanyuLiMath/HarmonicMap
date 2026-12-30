module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import HarmonicMap.SixSphere.SelfPairSum

/-!
# Cauchy for the pair average in (EA)

The reciprocal moment of III.1.11 is evaluated before normalizing by the spread.
This also gives the comparison when all axes coincide.
-/

@[expose] public section

namespace HarmonicMap

/-- The sum of reciprocal pair weights expressed by the cubic and reciprocal moments. -/
theorem self_ea_reciprocal {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∑ i, x i = (n : ℝ)) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 * (x i + x j) ^ 2 / (4 * x i * x j)
      = ((∑ i, x i ^ 3) * (∑ i, 1 / x i) - (n : ℝ) ^ 2) / 4 := by
  have h := self_pair_sum (fun i j => x i ^ 3 * (1 / x j) - x i * x j) (by
    intro i
    have hi := hx i
    field_simp
    ring)
  rw [show (n : ℝ) ^ 2 = (∑ i, x i) * (∑ i, x i) by rw [hs, sq],
    Fintype.sum_mul_sum, Fintype.sum_mul_sum, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  rw [h, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi := hx i
  have hj := hx j
  field_simp
  ring

/-- Weighted Cauchy for (EA) with no division by the spread. -/
theorem self_ea_cauchy {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 < x i)
    (hs : ∑ i, x i = (n : ℝ)) :
    ((n : ℝ) * ∑ i, (x i - 1) ^ 2) ^ 2 ≤
      (∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2)) *
      (((∑ i, x i ^ 3) * (∑ i, 1 / x i) - (n : ℝ) ^ 2) / 4) := by
  have hsum : (n : ℝ) * ∑ i, (x i - 1) ^ 2 =
      ∑ i, ∑ j ∈ Finset.Ioi i, (x i - x j) ^ 2 := by
    have h := self_pair_sum (fun i j => x i ^ 2 - x i * x j) (by intro i; ring)
    refine Eq.trans ?_ (h.trans ?_)
    · simp only [sub_sq, one_pow, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, ← Finset.sum_mul, hs]
      ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hsum, ← self_ea_reciprocal hx hs]
  have hf (i j : Fin n) : 0 ≤ (x i - x j) ^ 2 * (4 * x i * x j / (x i + x j) ^ 2) := by
    have hi := hx i
    have hj := hx j
    positivity
  have hg (i j : Fin n) : 0 ≤ (x i - x j) ^ 2 * (x i + x j) ^ 2 / (4 * x i * x j) := by
    have hi := hx i
    have hj := hx j
    positivity
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _ => Finset.sum_nonneg fun j _ => hf i j)
    (fun i _ => Finset.sum_nonneg fun j _ => hg i j) fun i _ => ?_
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.Ioi i)
    (fun j _ => hf i j) (fun j _ => hg i j) fun j _ => le_of_eq ?_
  have hi := hx i
  have hj := hx j
  field_simp

end HarmonicMap
