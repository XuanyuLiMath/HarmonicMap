module

public import HarmonicMap.SixSphere.SelfLNMoments
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Rounding the two low radius moments

III.7B.1 of `main.tex`, (FI1). Bound the two diagonal contributions
from below and enclose the signed off-diagonal contribution on both sides.
-/

open MeasureTheory
open scoped RealInnerProductSpace

public section

namespace HarmonicMap

local notation "𝔼" => EuclideanSpace ℝ (Fin 7)
local notation "𝕊" => Metric.sphere (0 : 𝔼) 1
local notation "μ" => sphereMeasure 𝔼

/-- Rational bounds for the radius contributions at `τ = 0.8`. -/
theorem self_ln_round (a : 𝔼) (ha : ‖a‖ = 1) :
    let ν := (μ).map (fun ξ : 𝕊 => (⟪(ξ : 𝔼), a⟫ : ℝ))
    0.0099 ≤ selfLKZero ν ^ 2 ∧ 0.5634 ≤ selfLKTwo ν ^ 2 ∧
      -0.629 ≤ 8.4 * selfLKZero ν * selfLKTwo ν ∧
      8.4 * selfLKZero ν * selfLKTwo ν ≤ -0.628 := by
  intro ν
  obtain ⟨h₀, h₂⟩ := self_ln_moments a ha
  rw [h₀, h₂]
  have pl : (3.141592 : ℝ) ^ 2 ≤ Real.pi ^ 2 :=
    pow_le_pow_left₀ (by norm_num) Real.pi_gt_d6.le 2
  have pu : Real.pi ^ 2 ≤ (3.141593 : ℝ) ^ 2 :=
    pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d6.le 2
  have rl : 12.124 ≤ Real.sqrt 147 := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have ru : Real.sqrt 147 ≤ 12.125 := by
    apply le_of_sq_le_sq _ (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith only [pl]
  · linarith only [pl]
  · linarith only [mul_le_mul pu ru (Real.sqrt_nonneg _) (sq_nonneg _)]
  · linarith only [mul_le_mul pl rl (by norm_num) (sq_nonneg _)]

end HarmonicMap
