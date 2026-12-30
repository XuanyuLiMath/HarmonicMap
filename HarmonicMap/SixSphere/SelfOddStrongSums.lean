module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Strong target sums for the angular-one cubic

III.3B.3, `main.tex` lines 12349–12370. The two terms involving the first
moment cancel. The third moment is zero when the variance vanishes.
-/

open Finset

public section

namespace HarmonicMap

/-- Linear and diagonal coefficients for the strong target in (RE12). -/
theorem self_odd_strong_sums {a δ : Fin 6 → ℝ} {l v : ℝ} (hs : ∑ i, δ i = 0)
    (hv : ∑ i, δ i ^ 2 = 7 * v) (ha : ∀ i, a i ^ 2 = (7 - l) / 6 + δ i) :
    let S := ∑ i, a i
    let T := ∑ i, a i * δ i
    let b := fun i => (11.5 + 4.5 * δ i) * a i + 2 * (S * δ i - T)
    let η := (∑ i, δ i ^ 3) / (7 * v)
    let d := 15.36 - 12.9 * v
    let D := fun i => d + 38 / 13 * δ i - 3.44 * δ i ^ 2
    (∑ i, a i * b i) = 11.5 * (7 - l) + 31.5 * v ∧
      (∑ i, D i * a i ^ 2) = d * (7 - l) + 7 * (38 / 13) * v -
        3.44 * (7 * v) * ((7 - l) / 6 + η) := by
  intro S T b η d D
  have h₀ : ∑ i, a i ^ 2 = 7 - l := by
    simp only [ha, sum_add_distrib, hs, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have h₁ : ∑ i, δ i * a i ^ 2 = 7 * v := by
    simp only [ha, mul_add, ← sq, sum_add_distrib, ← sum_mul, hs, hv, zero_mul, zero_add]
  constructor
  · have hb (i) : a i * b i = 11.5 * a i ^ 2 + 4.5 * (δ i * a i ^ 2) +
        2 * (S * (a i * δ i) - T * a i) := by
      unfold b
      ring
    simp only [hb, sum_add_distrib, ← mul_sum, sum_sub_distrib, h₀, h₁]
    unfold S T
    ring
  · have hη : ∑ i, δ i ^ 3 = 7 * v * η := by
      by_cases hz : 7 * v = 0
      · rw [hz] at hv
        have hd (i) : δ i = 0 := sq_eq_zero_iff.mp
          ((sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (δ k))).mp hv i (mem_univ i))
        simp [hd, hz]
      · exact (mul_div_cancel₀ _ hz).symm
    have h₂ : ∑ i, δ i ^ 2 * a i ^ 2 = 7 * v * ((7 - l) / 6 + η) := by
      have hc (i) : δ i ^ 2 * a i ^ 2 = δ i ^ 2 * ((7 - l) / 6) + δ i ^ 3 := by
        rw [ha]
        ring
      simp only [hc, sum_add_distrib, ← sum_mul, hv, hη, mul_add]
    have hD (i) : D i * a i ^ 2 = d * a i ^ 2 + 38 / 13 * (δ i * a i ^ 2) -
        3.44 * (δ i ^ 2 * a i ^ 2) := by
      unfold D
      ring
    simp only [hD, sum_sub_distrib, sum_add_distrib, ← mul_sum, h₀, h₁, h₂]
    ring

end HarmonicMap
