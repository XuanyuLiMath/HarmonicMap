module

public import HarmonicMap.SixSphere.SelfRENorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Norm comparison for the cubic forcing estimates

III.3D.1, `main.tex` lines 12959–12990. Scale both terms of the
centered norm estimate by √7. Comparing their squares avoids any
division by the norm of the centered axes.
-/

open Finset

public section

namespace HarmonicMap

/-- The two centered norms in (FI3), including zero spread. -/
theorem self_fi_ratio (t δ : Fin 6 → ℝ) {v ℓ S n : ℝ} (ht : ∑ i, t i = 0)
    (hn : ∑ i, t i ^ 2 = n) (hv : ∑ i, δ i ^ 2 = 7 * v)
    (hS : S ^ 2 = 36 * ((7 - ℓ) / 6) - 6 * n)
    (hd : ∀ i, δ i = (S / 3) * t i + t i ^ 2 - n / 6)
    (hl : 0 ≤ ℓ) (hl' : ℓ ≤ 0.10) (hn' : n ≤ 0.1255) :
    1.86 * Real.sqrt n ≤ Real.sqrt (7 * v) ∧ Real.sqrt (7 * v) ≤ 2.43 * Real.sqrt n := by
  let A := Real.sqrt (n / 7) * (2 * Real.sqrt ((7 - ℓ) / 6 - n / 6))
  let B := n * Real.sqrt (5 / 63)
  have hn₀ : 0 ≤ n := hn ▸ sum_nonneg fun _ _ => sq_nonneg _
  have h₇ : (0 : ℝ) ≤ 7 := by norm_num
  have hy : 0 ≤ (7 - ℓ) / 6 - n / 6 := by linarith only [hl', hn']
  have ha : (Real.sqrt 7 * A) ^ 2 = 4 * n * ((7 - ℓ) / 6 - n / 6) := by
    unfold A
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h₇, Real.sq_sqrt hy, Real.sq_sqrt (by positivity)]
    ring
  have ha₀ : 2.125 * Real.sqrt n ≤ Real.sqrt 7 * A := by
    apply le_of_sq_le_sq _ (by unfold A; positivity)
    rw [ha, mul_pow, Real.sq_sqrt hn₀]
    linarith only [hn₀, mul_le_mul_of_nonneg_left hl' hn₀, mul_le_mul_of_nonneg_left hn' hn₀]
  have ha₁ : Real.sqrt 7 * A ≤ 2.165 * Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [ha, mul_pow, Real.sq_sqrt hn₀]
    linarith only [hn₀, mul_nonneg hn₀ hl, sq_nonneg n]
  have hb : Real.sqrt 7 * B ≤ 0.265 * Real.sqrt n := by
    apply le_of_sq_le_sq _ (by positivity)
    unfold B
    rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt h₇, Real.sq_sqrt hn₀, Real.sq_sqrt (by norm_num)]
    linarith only [hn₀, mul_le_mul_of_nonneg_left hn' hn₀]
  have he : A - B ≤ Real.sqrt v ∧ Real.sqrt v ≤ A + B := self_re_norm t δ ht hn hv hS hd
  rw [Real.sqrt_mul h₇]
  constructor
  · linarith only [mul_le_mul_of_nonneg_left he.1 (Real.sqrt_nonneg 7), ha₀, hb]
  · linarith only [mul_le_mul_of_nonneg_left he.2 (Real.sqrt_nonneg 7), ha₁, hb]

end HarmonicMap
