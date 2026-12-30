module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Numerical certificates for the quadratic concentration table

III.1.10, `main.tex` lines 6913–6978. Increase each threshold by .0001.
An affine lower bound u for the six shifted axes and a fixed interpolation
point v give a cubic inequality in the deficit p of the last axis.
-/

public section

namespace HarmonicMap

/-- The five choices of the reciprocal majorant in the table after (TH). -/
theorem self_reciprocal_rows :
    let valid := fun D τ : ℝ =>
      ∀ p : ℝ, 0 < p → p ≤ τ →
        let S := 7 * (1 - τ) + p
        let A := 7 * (D + (1 - τ) ^ 2) - p ^ 2
        ∃ u v c : ℝ, 0 < u ∧ 0 < v ∧ c < v ∧
          2 * (v - c) * u ≤ v ^ 2 - c ^ 2 - A + 2 * v * S - 6 * v ^ 2 ∧
          p * (A - (2 * v + u) * S + 6 * (v ^ 2 + 2 * u * v)) ≤ u * v ^ 2
    valid 0.36 0.0401 ∧ valid 0.335 0.0701 ∧ valid 0.30 0.1001 ∧
      valid 0.25 0.1351 ∧ valid 0.20 0.1501 := by
  intro valid
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro p hp hp' S A
    refine ⟨0.0211 + 1.0821 * p, 1.339, 0.0646, by positivity, by norm_num, by norm_num, ?_, ?_⟩
    · dsimp only [S, A]
      linarith only [hp, hp', sq_nonneg (p - 0.0401)]
    · dsimp only [S, A]
      linarith only [hp, hp', mul_nonneg hp.le (sub_nonneg.mpr hp'), pow_nonneg hp.le 3]
  · intro p hp hp' S A
    refine ⟨0.025 + 1.1477 * p, 1.2948, 0.1056, by positivity, by norm_num, by norm_num, ?_, ?_⟩
    · dsimp only [S, A]
      linarith only [hp, hp', sq_nonneg (p - 0.0701)]
    · dsimp only [S, A]
      linarith only [hp, hp', mul_nonneg hp.le (sub_nonneg.mpr hp'), pow_nonneg hp.le 3]
  · intro p hp hp' S A
    refine ⟨0.0575 + 1.269 * p, 1.243, 0.1846, by positivity, by norm_num, by norm_num, ?_, ?_⟩
    · dsimp only [S, A]
      linarith only [hp, hp', sq_nonneg (p - 0.1001)]
    · dsimp only [S, A]
      linarith only [hp, hp', mul_nonneg hp.le (sub_nonneg.mpr hp'), pow_nonneg hp.le 3]
  · intro p hp hp' S A
    refine ⟨0.1233 + 1.5611 * p, 1.171, 0.3343, by positivity, by norm_num, by norm_num, ?_, ?_⟩
    · dsimp only [S, A]
      linarith only [hp, hp', sq_nonneg (p - 0.1351)]
    · dsimp only [S, A]
      linarith only [hp, hp', mul_nonneg hp.le (sub_nonneg.mpr hp'), pow_nonneg hp.le 3]
  · intro p hp hp' S A
    refine ⟨0.2195 + 2.3714 * p, 1.1048, 0.5756, by positivity, by norm_num, by norm_num, ?_, ?_⟩
    · dsimp only [S, A]
      linarith only [hp, hp', sq_nonneg (p - 0.1501)]
    · dsimp only [S, A]
      linarith only [hp, hp', mul_nonneg hp.le (sub_nonneg.mpr hp'), pow_nonneg hp.le 3]

end HarmonicMap
