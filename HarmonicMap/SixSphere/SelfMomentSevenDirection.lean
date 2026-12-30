module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Norms of the moment directions

III.3E.4, `main.tex` lines 13309–13318 and 13373–13404. The
normalization of the two moments gives a weighted Cauchy–Schwarz
bound for the directions in (M.7) and the scalar terms in (M.9).
-/

open Finset

public section

namespace HarmonicMap

/-- Squared norm of a linear combination of the normalized moment vectors. -/
theorem self_moment_seven_combination (b v : Fin 6 → ℝ)
    (h : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1) (c₁ c₂ : ℝ) :
    ∑ i, (c₁ * b i + c₂ * v i) ^ 2 ≤ c₁ ^ 2 / 12 + c₂ ^ 2 / 168 := by
  calc
    _ ≤ ∑ i, (c₁ ^ 2 / 12 + c₂ ^ 2 / 168) * (12 * b i ^ 2 + 168 * v i ^ 2) := by
      refine sum_le_sum fun i _ => ?_
      linarith only [sq_nonneg (14 * c₁ * v i - c₂ * b i)]
    _ = _ := by rw [← mul_sum, sum_add_distrib, ← mul_sum, ← mul_sum, h, mul_one]

/-- Bounds on the directions for the two lowest scalar pairings and the tail. -/
theorem self_moment_seven_direction (b v : Fin 6 → ℝ)
    (h : 12 * (∑ i, b i ^ 2) + 168 * (∑ i, v i ^ 2) = 1) :
    let t := fun i => 0.6 * b i + 8 * v i
    let d := fun i => -0.5 * b i
    Real.sqrt (∑ i, t i ^ 2) ≤ 0.642 ∧ Real.sqrt (∑ i, b i ^ 2) < 0.289 ∧
      Real.sqrt (∑ i, (8 * t i + 9 * d i) ^ 2) / 2 < 2.48 ∧
      Real.sqrt (∑ i, (8 * t i + 20 * d i) ^ 2) / 2 < 2.59 := by
  intro t d
  have hc := self_moment_seven_combination b v h
  refine ⟨Real.sqrt_le_iff.mpr ⟨by norm_num, (hc 0.6 8).trans (by norm_num)⟩, ?_, ?_, ?_⟩
  · have hb := hc 1 0
    simp only [one_mul, zero_mul, add_zero] at hb
    exact (Real.sqrt_lt' (by norm_num)).mpr (hb.trans_lt (by norm_num))
  · have h₉ (i) : 8 * t i + 9 * d i = 0.3 * b i + 64 * v i := by unfold t d; ring
    simp_rw [h₉]
    rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]
    exact (hc 0.3 64).trans_lt (by norm_num)
  · have h₂₀ (i) : 8 * t i + 20 * d i = -5.2 * b i + 64 * v i := by unfold t d; ring
    simp_rw [h₂₀]
    rw [div_lt_iff₀ (by norm_num), Real.sqrt_lt' (by norm_num)]
    exact (hc (-5.2) 64).trans_lt (by norm_num)

end HarmonicMap
