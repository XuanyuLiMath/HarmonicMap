module

public import HarmonicMap.SixSphere.SelfHTBound
public import HarmonicMap.SixSphere.SelfModeDirections
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Independent transverse degrees for the two directions

III.5B.3 of `main.tex`. Optimize over the six bounds in each direction
separately before combining them by the strong moment inequality.
-/

open Finset MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝓛" => Lp ℝ 2 (sphereMeasure 𝔽)

private theorem ht_max_block (u m h : ℝ) :
    ∃ i ≤ 5, 0 ≤ selfHTBlock i u m h ∧
      ∀ p ≤ 5, selfHTBlock p u m h ≤ selfHTBlock i u m h := by
  obtain ⟨i, hi, hm⟩ := exists_max_image (range 6) (fun p => selfHTBlock p u m h)
    ⟨0, by simp⟩
  refine ⟨i, Nat.le_of_lt_succ (mem_range.mp hi), ?_,
    fun p hp => hm p (mem_range.mpr (Nat.lt_succ_of_le hp))⟩
  refine le_trans ?_ (hm 5 (by simp))
  norm_num [selfHTBlock]
  positivity

private theorem ht_direction_cost {A B C X Y : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hx : 0 ≤ X) (hy : 0 ≤ Y) (hc : A / 12 + B / 160 ≤ C) :
    Real.sqrt ((Real.sqrt A * X * Y) ^ 2 / 12 + (Real.sqrt B * X * Y) ^ 2 / 160) ≤
      Real.sqrt C * X * Y := by
  have hz : 0 ≤ C := le_trans (by positivity) hc
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by positivity), mul_pow, mul_pow, Real.sq_sqrt ha, mul_pow, mul_pow,
    Real.sq_sqrt hb, mul_pow, mul_pow, Real.sq_sqrt hz]
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg X) (sq_nonneg Y))]

/-- A two-direction comparison with the normalized lowering mass retained. -/
theorem self_ht_directions (b v : 𝔽) (σ : ℝ) (hσ : 12 * ‖b‖ ^ 2 + 160 * ‖v‖ ^ 2 ≤ σ)
    (j m h j' m' h' C : ℝ)
    (hw : ∀ i ≤ 5, ∀ k ≤ 5, selfHTBlock i (j + m) m h / 12 +
      selfHTBlock k (j' + m') m' h' / 160 ≤ C)
    {x y : Fin 6 → 𝓛} (hx : ∀ l, x l ∈ sphericalHarmonic 5 3)
    (hy : ∀ l, y l ∈ sphericalHarmonic 5 4) :
    let L := (selfModeV 3)⁻¹ • (∑ k, degreeStep 5 2 k (x k))
    let X := Real.sqrt ((∑ k, ‖x k‖ ^ 2) - 0.375 * ‖L‖ ^ 2)
    let Y := Real.sqrt (∑ k, ‖y k‖ ^ 2)
    |selfModeInteraction (j • b + j' • v) ((m - h) • b + (m' - h') • v)
      ((m + h) • b + (m' + h') • v) x y| ≤ Real.sqrt C * X * Y * Real.sqrt σ := by
  intro L X Y
  obtain ⟨i, hi, ha, h₁⟩ := ht_max_block (j + m) m h
  obtain ⟨k, hk, hb, h₂⟩ := ht_max_block (j' + m') m' h'
  let A := selfHTBlock i (j + m) m h
  let B := selfHTBlock k (j' + m') m' h'
  refine (self_mode_directions b v σ hσ j (m - h) (m + h) j' (m' - h') (m' + h')
    (Real.sqrt A * X * Y) (Real.sqrt B * X * Y) x y ?_ ?_).trans
    (mul_le_mul_of_nonneg_right
      (ht_direction_cost ha hb (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (hw i hi k hk))
      (Real.sqrt_nonneg _))
  · intro a hA
    have hq := self_ht_bound hA (j + m) m h h₁ hx hy
    rw [add_sub_cancel_right] at hq
    exact hq
  · intro a hA
    have hq := self_ht_bound hA (j' + m') m' h' h₂ hx hy
    rw [add_sub_cancel_right] at hq
    exact hq

end HarmonicMap
