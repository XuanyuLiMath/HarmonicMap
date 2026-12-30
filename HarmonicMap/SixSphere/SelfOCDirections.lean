module

public import HarmonicMap.SixSphere.SelfOCBound
public import HarmonicMap.SixSphere.SelfModeDirections
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two input directions at degree two

III.5D.2 and III.5G.2 of `main.tex`. The same weighted Cauchy
estimate on b and v suffices at both radial parities.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem oc_cost_pair {A B C X Y σ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hs : 0 ≤ σ) (hc : (A / 12 + B / 160) * σ ≤ C) :
    Real.sqrt ((Real.sqrt A * X * Y) ^ 2 / 12 + (Real.sqrt B * X * Y) ^ 2 / 160) *
      Real.sqrt σ ≤ Real.sqrt C * X * Y := by
  have hz : 0 ≤ C := le_trans (by positivity) hc
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hs, mul_pow, mul_pow,
    Real.sq_sqrt ha, mul_pow, mul_pow, Real.sq_sqrt hb, mul_pow, mul_pow, Real.sq_sqrt hz]
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg X) (sq_nonneg Y))]

/-- An angular cost bound using the two uniform squared matrix bounds. -/
theorem self_oc_directions (b v : 𝔽) (σ : ℝ) (hσ : 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2 ≤ σ)
    (even : Bool) (j m h j' m' h' : ℝ) {A B C : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h₁ : ∀ i ≤ 4, selfOCBlock even true i (j + m) m h ≤ A)
    (h₂ : ∀ i ≤ 4, selfOCBlock even false i (j' + m') m' h' ≤ B)
    (hc : (A / 12 + B / 160) * σ ≤ C)
    {x y : Fin 6 → 𝓛} (hx : ∀ l, x l ∈ sphericalHarmonic 5 2)
    (hy : ∀ l, y l ∈ sphericalHarmonic 5 3) :
    let δ : ℝ := if even then 0.5 else 0
    let L := (selfModeV 2)⁻¹ • (∑ k, degreeStep 5 1 k (x k))
    let N := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (y k))
    let X := Real.sqrt ((∑ k, ‖x k‖ ^ 2) - δ * ‖L‖ ^ 2)
    let Y := Real.sqrt ((∑ k, ‖y k‖ ^ 2) + δ * ‖N‖ ^ 2)
    |selfModeInteraction (j • b + j' • v) ((m - h) • b + (m' - h') • v)
      ((m + h) • b + (m' + h') • v) x y| ≤ Real.sqrt C * X * Y := by
  intro δ L N X Y
  have hs : 0 ≤ σ := le_trans (by positivity) hσ
  refine (self_mode_directions b v σ hσ j (m - h) (m + h) j' (m' - h') (m' + h')
    (Real.sqrt A * X * Y) (Real.sqrt B * X * Y) x y ?_ ?_).trans
    (oc_cost_pair ha hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hs hc)
  · intro a hA
    have hq := self_oc_bound hA even true (j + m) m h h₁ hx hy
    rw [add_sub_cancel_right] at hq
    exact hq
  · intro a hA
    have hq := self_oc_bound hA even false (j' + m') m' h' h₂ hx hy
    rw [add_sub_cancel_right] at hq
    exact hq

end HarmonicMap
