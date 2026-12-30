module

public import HarmonicMap.SixSphere.SelfEvenPriceExpand
public import HarmonicMap.SixSphere.SelfEvenPriceDiag
import HarmonicMap.SixSphere.SelfEvenTenDeviation
import Mathlib.Algebra.Order.Chebyshev

/-!
# Diagonal comparison including the trace term

III.3C.4, `main.tex` lines 12622–12714. Apply the three scalar
bounds to a row of the matrix decomposition. The zonal term
retains a reserve for the skew square.
-/

open Finset

public section

namespace HarmonicMap

private theorem even_price_cauchy {δ f : Fin 6 → ℝ} {m : ℝ} (hm : 0 ≤ m)
    (h₂ : ∑ i, δ i ^ 2 = 7 * m ^ 2) :
    |∑ i, δ i * f i| ≤ Real.sqrt 7 * m * Real.sqrt (∑ i, f i ^ 2) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity), ← h₂]
  exact sum_mul_sq_le_sq_mul_sq univ δ f

private theorem even_price_mix {a b c : ℝ} (h : |b| ≤ c) :
    -(2 * |a| * c) ≤ 2 * a * b := by
  have ha : |2 * a * b| ≤ 2 * |a| * c := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left h (by positivity)
  exact (abs_le.mp ha).1

/-- The diagonal part of the scalar comparison for a single target row. -/
theorem self_even_price_pay {m ℓ d q : ℝ} (hm : 0 ≤ m) (hm' : m ≤ 0.243)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hd : 38.18 ≤ d) (hd' : d ≤ 41.34 - 31.47 * ℓ)
    (hq : 49.47 ≤ q) (hq' : q ≤ 49.48)
    {δ f : Fin 6 → ℝ} (hδ : ∑ i, δ i = 0) (h₂ : ∑ i, δ i ^ 2 = 7 * m ^ 2)
    (hf : ∑ i, f i = 0) (a : ℝ) :
    let K := 27.636 + 20.5 * m
    let S := 7 * d ^ 2 / 6 + 7 * m ^ 2 * q ^ 2
    let w := (4 : ℝ) / 143 - 2 / 63 + 16 / 847
    let h' := (24 : ℝ) / 143 - 16 / 121
    let A := 9.8563 + 12.293 * ((7 - ℓ) / 6) + 276 / (77 * 6) -
      (2 / 143 * S + h' * (d ^ 2 / 36)) / K
    let B := 12.293 + 72 / 11 - h' * d * q / (3 * K)
    let C := -h' * q ^ 2 / K
    let E := 9.8563 + 12.293 * ℓ - 276 / 77 - (2 / 143 * S + h' * d ^ 2) / K
    let R := fun i => A + B * δ i + C * δ i ^ 2
    let s := ∑ i, δ i * f i
    (4.8 + 15 * ℓ + (176 / 9) ^ 2 * 0.312 * m ^ 2 / K) * (42 * a ^ 2) +
      (23.4 * (1 - m / 0.243) + 13.08 * (m / 0.243)) * (∑ i, f i ^ 2) -
      2 * (1.35 * (m / 0.243)) * (Real.sqrt 42 * |a|) * Real.sqrt (∑ i, f i ^ 2) ≤
      (∑ i, R i * (f i - a) ^ 2) + E * (6 * a) ^ 2 - w * (7 * d * a - q * s) ^ 2 / K := by
  intro K S w h' A B C E R s
  let t := ∑ i, δ i ^ 2 * f i
  let D := Real.sqrt (∑ i, f i ^ 2)
  have hd₁ : d ≤ 41.34 := by linarith only [hd', hl]
  have hs : |s| ≤ Real.sqrt 7 * m * D := even_price_cauchy hm h₂
  have ht := (self_even_ten_deviation hm hδ h₂ hf).2
  have hc := self_even_price_cross hm hm' hd hd₁ hq hq' (Real.sqrt_nonneg _) hs ht
  have hZ := self_even_price_zonal hm hm' hl hl' hd hd' hq hq'
  have hF := self_even_price_diag hm hm' hl hl' hd hd₁ hq hq' hδ h₂ hf
  refine le_trans ?_ (le_of_eq (self_even_price_expand hδ h₂ hf A B C E a w d q K).symm)
  have hmixed : -(2 * |a| * (1.35 * Real.sqrt 42 * (m / 0.243) * D)) ≤
      2 * a * ((-B + 7 * w * d * q / K) * s - C * t) := even_price_mix hc
  refine le_trans (le_of_eq ?_) (add_le_add
    (add_le_add (mul_le_mul_of_nonneg_right hZ (sq_nonneg a)) hF) hmixed)
  change _ = 42 * (4.8 + 15 * ℓ + (176 / 9) ^ 2 * 0.312 * m ^ 2 / K) * a ^ 2 +
      (23.4 * (1 - m / 0.243) + 13.08 * (m / 0.243)) * (∑ i, f i ^ 2) +
      -(2 * |a| * (1.35 * Real.sqrt 42 * (m / 0.243) * D))
  unfold D
  ring

end HarmonicMap
