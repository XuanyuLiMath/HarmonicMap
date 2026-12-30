module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The square cost of the centered trial in (G8)

III.1.15, `main.tex` lines 8126–8140. Use the quadratic majorant
obtained from the nonnegative remainder
`(x - .45) * ((x - y) - (5 / 48) * x)² / x`.
Its linear term in the centered variable sums to zero.
-/

open Finset

public section

namespace HarmonicMap

private theorem g_eight_square_majorant {a : ℝ} (ha : 0.45 ≤ a) (y : ℝ) :
    0.45 * ((a - y) ^ 2 / a) ≤ (43 / 48) ^ 2 * (a - y) ^ 2 +
      ((5 / 48) ^ 2 * (2 * y - 0.45) - 2 * (5 / 48) * (y - 0.45)) * (a - y) +
      (5 / 48) ^ 2 * y * (y - 0.45) := by
  rw [← mul_div_assoc, div_le_iff₀ (by linarith only [ha])]
  linarith only [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg ((a - y) - 5 / 48 * a))]

/-- **III.1.15**, the bound on `T` for the six centered axes at `τ² v = .0174²`. -/
theorem self_g_eight_square {x : Fin 6 → ℝ} {y v τ : ℝ} (hx : ∀ i, 0.45 ≤ x i)
    (hs : ∑ i, x i = 6 * y) (hv : ∑ i, (x i - y) ^ 2 = 7 * v)
    (hy : 6.8 / 6 ≤ y) (hy' : y ≤ 7 / 6) (hv' : 1 / 12 ≤ v) (ht : τ ^ 2 * v = 0.0174 ^ 2) :
    ∑ i, x i * (-τ * (x i - y) / x i) ^ 2 ≤ 0.00425 := by
  have hc : ∑ i, (x i - y) = 0 := by
    rw [sum_sub_distrib, hs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have h := sum_le_sum (s := univ) fun i _ => g_eight_square_majorant (hx i) y
  simp only [sum_add_distrib, ← mul_sum, hv, hc, mul_zero, add_zero, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at h
  have hscale : 6 * y * (y - 0.45) ≤ 43 / 5 * (7 * v) := by
    have hq : 0 ≤ 7 / 6 + y - 0.45 := by linarith only [hy]
    linarith only [mul_nonneg (sub_nonneg.mpr hy') hq, hv']
  have hb : 0.45 * (∑ i, (x i - y) ^ 2 / x i) ≤ 7 * v * (43 / 48) := by
    linarith only [h, hscale]
  have he (i : Fin 6) : x i * (-τ * (x i - y) / x i) ^ 2 = τ ^ 2 * ((x i - y) ^ 2 / x i) := by
    have hi : 0 < x i := by linarith only [hx i]
    field_simp
  simp only [he, ← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg τ), ht]

end HarmonicMap
