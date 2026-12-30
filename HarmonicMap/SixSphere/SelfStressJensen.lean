module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pairs with the least axis

III.1.16, `main.tex` lines 8494–8508. The rational function in (RE)
lies above its tangent at the mean of the other axes. Summing cancels
the linear term, also when all the axes agree.
-/

public section

namespace HarmonicMap

private theorem stress_pair_tangent {l x y : ℝ} (hl : 0 < l) (hy : l ≤ y) (hx : l ≤ x) :
    (y - l) ^ 2 * (4 * y * l / (y + l) ^ 2) +
      (4 * l - 32 * l ^ 3 * y / (y + l) ^ 3) * (x - y) ≤
    (x - l) ^ 2 * (4 * x * l / (x + l) ^ 2) := by
  have hx0 := hl.trans_le hx
  have hy0 := hl.trans_le hy
  have hyl := sub_nonneg.mpr hy
  apply sub_nonneg.mp
  calc
    0 ≤ 16 * l ^ 3 * (x - y) ^ 2 * (2 * y * x + l * (y - l)) /
        ((x + l) ^ 2 * (y + l) ^ 3) := by positivity
    _ = _ := by field_simp; ring

/-- Jensen's inequality for the contribution of the least axis to (RE). -/
theorem self_stress_jensen {n : ℕ} {x : Fin n → ℝ} {l y : ℝ}
    (hl : 0 ≤ l) (hy : l ≤ y) (hx : ∀ i, l ≤ x i) (hsum : ∑ i, x i = (n : ℝ) * y) :
    (n : ℝ) * ((y - l) ^ 2 * (4 * y * l / (y + l) ^ 2)) ≤
      ∑ i, (x i - l) ^ 2 * (4 * x i * l / (x i + l) ^ 2) := by
  rcases hl.eq_or_lt with rfl | hl
  · simp
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => stress_pair_tangent hl hy (hx i)
  rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum] at h
  simpa only [Finset.sum_sub_distrib, hsum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_self,
    mul_zero, add_zero] using h

end HarmonicMap
