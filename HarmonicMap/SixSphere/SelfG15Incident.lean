module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# The six pairs incident to the last axis in (J10)

III.1.23, `main.tex` lines 9564–9576. Bound the denominator at the
largest allowed last axis. The resulting quadratic inequality holds
at both endpoints of the first six axes. Cauchy then keeps the
square of the mean in the second term of (LR).
-/

open Finset

public section

namespace HarmonicMap

private theorem g_fifteen_incident_weight {x ℓ : ℝ} (hx : 0.563 ≤ x) (hx' : x ≤ 1.754)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) :
    0.248 * ℓ ≤ x * ℓ / ((x + 2 * ℓ) * (ℓ + 2 * x)) := by
  have hx₀ : 0 < x := by linarith only [hx]
  have hden : (x + 2 * ℓ) * (ℓ + 2 * x) ≤ (x + 0.20) * (0.10 + 2 * x) :=
    mul_le_mul (by linarith only [hl']) (by linarith only [hl']) (by positivity) (by positivity)
  have h : 0.248 * ((x + 2 * ℓ) * (ℓ + 2 * x)) ≤ x := by
    linarith only [hden, hx', mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx')]
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right h hl]

/-- **III.1.23, (LR).** The incident pairs contribute at least `.0185 ℓ`
before division by the normalized energy. -/
theorem self_g_fifteen_incident {z : Fin 6 → ℝ} {y ℓ a : ℝ}
    (hx : ∀ i, 0.563 ≤ z i ∧ z i ≤ 1.754) (hs : ∑ i, z i = 6 * y) (hy : 1.15 ≤ y)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (ha : a ≤ 0.148) :
    let I := fun i => z i * ℓ / ((z i + 2 * ℓ) * (ℓ + 2 * z i))
    0.0185 * ℓ ≤ (35 / 22) / 147 * ∑ i, I i *
      ((3 * 0.44 - 2 * a) * (z i - ℓ) + 3 * 0.30 * (z i - y)) ^ 2 := by
  intro I
  let w := fun i => (3 * 0.44 - 2 * a) * (z i - ℓ) + 3 * 0.30 * (z i - y)
  have hm : 1.024 * 1.05 ≤ (3 * 0.44 - 2 * a) * (y - ℓ) :=
    mul_le_mul (by linarith only [ha]) (by linarith only [hy, hl'])
      (by norm_num) (by linarith only [ha])
  have hw : 6 * (1.024 * 1.05) ≤ ∑ i, w i := by
    simp only [w, sum_add_distrib, ← mul_sum, sum_sub_distrib, hs, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    linarith only [hm]
  have hc := sum_mul_sq_le_sq_mul_sq univ (fun _ : Fin 6 => (1 : ℝ)) w
  simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_ofNat, mul_one] at hc
  have hsq : 6 * (1.024 * 1.05) ^ 2 ≤ ∑ i, w i ^ 2 := by
    linarith only [hc, pow_le_pow_left₀ (by norm_num) hw 2]
  have hi : 0.248 * ℓ * (∑ i, w i ^ 2) ≤ ∑ i, I i * w i ^ 2 := by
    rw [mul_sum]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
      (g_fifteen_incident_weight (hx i).1 (hx i).2 hl hl') (sq_nonneg _)
  change 0.0185 * ℓ ≤ (35 / 22) / 147 * ∑ i, I i * w i ^ 2
  linarith only [hi, mul_le_mul_of_nonneg_left hsq hl, hl]

end HarmonicMap
