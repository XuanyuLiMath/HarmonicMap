module

public import HarmonicMap.SixSphere.SelfEvenTenZonal
public import HarmonicMap.SixSphere.SelfEvenTenCross
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring

/-!
# Diagonal expansion in the zonal and strong components

III.3C.4, `main.tex` lines 12622–12714. Write the seventh entry
as 6a and the first six as fᵢ - a. The squared zonal mass is
42a² and the strong diagonal f has zero trace.
-/

open Finset

public section

namespace HarmonicMap

/-- Collect the pure and mixed diagonal terms, including the trace correction. -/
theorem self_even_price_expand {δ f : Fin 6 → ℝ} {m : ℝ}
    (hδ : ∑ i, δ i = 0) (h₂ : ∑ i, δ i ^ 2 = 7 * m ^ 2) (hf : ∑ i, f i = 0)
    (A B C E a w d q K : ℝ) :
    let R := fun i => A + B * δ i + C * δ i ^ 2
    let s := ∑ i, δ i * f i
    let t := ∑ i, δ i ^ 2 * f i
    (∑ i, R i * (f i - a) ^ 2) + E * (6 * a) ^ 2 - w * (7 * d * a - q * s) ^ 2 / K =
      (6 * A + 7 * m ^ 2 * C + 36 * E - w * 49 * d ^ 2 / K) * a ^ 2 +
      ((∑ i, R i * f i ^ 2) - w * q ^ 2 * s ^ 2 / K) +
      2 * a * ((-B + 7 * w * d * q / K) * s - C * t) := by
  intro R s t
  have hr : (∑ i, R i) = 6 * A + 7 * m ^ 2 * C := by
    simp only [R, sum_add_distrib, ← mul_sum, hδ, h₂, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hp : (∑ i, R i * f i) = B * s + C * t := by
    simp only [R, add_mul, mul_assoc, sum_add_distrib, ← mul_sum, hf, s, t, mul_zero, zero_add]
  have he (i) : R i * (f i - a) ^ 2 =
      R i * f i ^ 2 - 2 * a * (R i * f i) + a ^ 2 * R i := by ring
  rw [sum_congr rfl (fun i _ => he i), sum_add_distrib, sum_sub_distrib,
    ← mul_sum, ← mul_sum, hr, hp]
  ring

/-- The pure zonal contribution includes the reserve for its skew square. -/
theorem self_even_price_zonal {m ℓ d q : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hd : 38.18 ≤ d) (hd' : d ≤ 41.34 - 31.47 * ℓ)
    (hq : 49.47 ≤ q) (hq' : q ≤ 49.48) :
    let K := 27.636 + 20.5 * m
    let S := 7 * d ^ 2 / 6 + 7 * m ^ 2 * q ^ 2
    let w := (4 : ℝ) / 143 - 2 / 63 + 16 / 847
    let h' := (24 : ℝ) / 143 - 16 / 121
    let A := 9.8563 + 12.293 * ((7 - ℓ) / 6) + 276 / (77 * 6) -
      (2 / 143 * S + h' * (d ^ 2 / 36)) / K
    let C := -h' * q ^ 2 / K
    let E := 9.8563 + 12.293 * ℓ - 276 / 77 - (2 / 143 * S + h' * d ^ 2) / K
    42 * (4.8 + 15 * ℓ + (176 / 9) ^ 2 * 0.312 * m ^ 2 / K) ≤
      6 * A + 7 * m ^ 2 * C + 36 * E - w * 49 * d ^ 2 / K := by
  intro K S w h' A C E
  have hx : 4.8 + 15 * ℓ ≤
      9.8563 + 12.293 * (1 + 5 * ℓ) / 6 - (276 / 77) * (5 / 6) -
      (2 / 143 * S + w * (7 * d ^ 2 / 6) + h' * (217 * d ^ 2 / 252 + 7 * m ^ 2 * q ^ 2 / 42) +
       (176 / 9) ^ 2 * 0.312 * m ^ 2) / K := self_even_ten_zonal hm hm' hl hl' hd hd' hq hq'
  unfold A C E
  simp only [div_eq_mul_inv] at hx ⊢
  linarith only [hx]

/-- The coefficient of twice the unnormalized zonal amplitude. -/
theorem self_even_price_cross {m d q D s t : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hd : 38.18 ≤ d) (hd' : d ≤ 41.34) (hq : 49.47 ≤ q) (hq' : q ≤ 49.48)
    (hD : 0 ≤ D) (hs : |s| ≤ Real.sqrt 7 * m * D)
    (ht : |t| ≤ Real.sqrt (5 / 9) * (7 * m ^ 2) * D) :
    let K := 27.636 + 20.5 * m
    let w := (4 : ℝ) / 143 - 2 / 63 + 16 / 847
    let h' := (24 : ℝ) / 143 - 16 / 121
    let B := 12.293 + 72 / 11 - h' * d * q / (3 * K)
    let C := -h' * q ^ 2 / K
    |(-B + 7 * w * d * q / K) * s - C * t| ≤ 1.35 * Real.sqrt 42 * (m / 0.243) * D := by
  intro K w h' B C
  refine le_trans (le_of_eq ?_) (self_even_ten_cross hm hm' hd hd' hq hq' hD hs ht)
  apply congrArg abs
  unfold B C
  rw [div_mul_eq_div_div]
  unfold K w h'
  ring

end HarmonicMap
