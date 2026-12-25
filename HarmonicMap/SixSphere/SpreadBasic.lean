module

public import HarmonicMap.Defs.SixSphere
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Elementary bounds for the spread of seven numbers

The spread `d = (1/7) ∑ (x_i - 1)²` is nonnegative, and `(x_i - 1)² ≤ 6 d` if the numbers `x_i` have
sum seven (`main.tex` line 3757).
-/

@[expose] public section

namespace HarmonicMap

/-- `spread x ≥ 0`. -/
theorem spread_nonneg (x : Fin 7 → ℝ) : 0 ≤ spread x := by
  rw [spread]
  exact div_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (by norm_num)

/-- `(x_i - 1)² ≤ 6 d` for seven numbers with sum seven. -/
theorem sq_sub_one_le_spread {x : Fin 7 → ℝ} (hsum : ∑ i, x i = 7) (i : Fin 7) :
    (x i - 1) ^ 2 ≤ 6 * spread x := by
  have h1 : ∑ j ∈ Finset.univ.erase i, (x j - 1) = -(x i - 1) := by
    have h := Finset.add_sum_erase Finset.univ (fun j => x j - 1) (Finset.mem_univ i)
    simp only [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at h ⊢
    push_cast at h ⊢
    linarith
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ.erase i) (f := fun j => x j - 1)
  rw [h1, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at h2
  have h3 := Finset.add_sum_erase Finset.univ (fun j => (x j - 1) ^ 2) (Finset.mem_univ i)
  have h4 : ∑ j, (x j - 1) ^ 2 = 7 * spread x := by rw [spread]; ring
  rw [h4] at h3
  push_cast at h2
  linarith

end HarmonicMap
