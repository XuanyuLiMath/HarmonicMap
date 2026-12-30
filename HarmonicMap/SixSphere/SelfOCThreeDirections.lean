module

public import HarmonicMap.SixSphere.SelfOCThreeBound
public import HarmonicMap.SixSphere.SelfModeDirections
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two arbitrary directions at angular degree one

III.5E.1 of `main.tex`. Combine the two vector bounds with the
weights 20 and 280 in g. The angular weights are the same for both
directions.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem oc_three_cauchy {A B D X Y : ℝ}
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hd : 0 < D) (hx : 0 ≤ X) (hy : 0 ≤ Y) (u v : ℝ) :
    u * (Real.sqrt (A / D) * X * Y) + v * (Real.sqrt (B / D) * X * Y) ≤
      Real.sqrt (((A / 20 + B / 280) / D) * (20 * u ^ 2 + 280 * v ^ 2)) * X * Y := by
  rw [← mul_assoc u, ← mul_assoc u, ← mul_assoc v, ← mul_assoc v, ← add_mul, ← add_mul]
  refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hx) hy
  apply Real.le_sqrt_of_sq_le
  have h := sq_nonneg (14 * v * Real.sqrt (A / D) - u * Real.sqrt (B / D))
  rw [sub_sq, mul_pow, mul_pow u, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at h
  rw [add_sq, mul_pow, mul_pow v, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  simp only [div_eq_mul_inv] at h ⊢
  linarith only [h]

/-- Weighted bounds for a pair of arbitrary directions in (OC3). -/
theorem self_oc_three_directions (b v : 𝔽) (r j m h j' m' h' : ℝ)
    {C D LA LH WA WN WY : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h₁ : ∀ p ≤ 3, selfOCThreeBlock p r (j + m) m h ≤ C)
    (h₂ : ∀ p ≤ 3, selfOCThreeBlock p r (j' + m') m' h' ≤ D)
    (hLA : 0 < LA) (hLH : 0 < LH) (hWA : 0 < WA) (hWN : 0 < WN) (hWY : 0 < WY)
    (hA : WY ≤ (1.29 - 0.35 * r ^ 2) * WA) (hN : WY ≤ (1.07 - 0.32 * r ^ 2) * WN)
    (hh : LA ≤ (1 + 0.60 * r ^ 2) * LH)
    {x y : Fin 6 → 𝓛} (hx : ∀ l, x l ∈ sphericalHarmonic 5 1)
    (hy : ∀ l, y l ∈ sphericalHarmonic 5 2) :
    let g := 20 * ‖b‖ ^ 2 + 280 * ‖v‖ ^ 2
    let L := (selfModeV 1)⁻¹ • (∑ k, degreeStep 5 0 k (x k))
    let A := (selfModeU 2)⁻¹ • (∑ k, degreeStep 5 3 k (y k))
    let Y := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (y k))
    let X := Real.sqrt (LA * ((∑ k, ‖x k‖ ^ 2) - ‖L‖ ^ 2) + LH * ‖L‖ ^ 2)
    let Z := Real.sqrt (WA * ‖A‖ ^ 2 + WN * ((∑ k, ‖y k‖ ^ 2) - ‖A‖ ^ 2 - ‖Y‖ ^ 2) +
      WY * ‖Y‖ ^ 2)
    |selfModeInteraction (j • b + j' • v) ((m - h) • b + (m' - h') • v)
      ((m + h) • b + (m' + h') • v) x y| ≤
      Real.sqrt (((C / 20 + D / 280) / (WY * LA)) * g) * X * Z := by
  intro g L A Y X Z
  refine (self_mode_directions_raw b v j (m - h) (m + h) j' (m' - h') (m' + h')
    (Real.sqrt (C / (WY * LA)) * X * Z) (Real.sqrt (D / (WY * LA)) * X * Z) x y ?_ ?_).trans
    (oc_three_cauchy hC hD (mul_pos hWY hLA) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) _ _)
  · intro a ha
    have hq := self_oc_three_bound ha r (j + m) m h hC h₁ hLA hLH hWA hWN hWY hA hN hh hx hy
    rw [add_sub_cancel_right] at hq
    exact hq
  · intro a ha
    have hq := self_oc_three_bound ha r (j' + m') m' h' hD h₂ hLA hLH hWA hWN hWY hA hN hh hx hy
    rw [add_sub_cancel_right] at hq
    exact hq

end HarmonicMap
