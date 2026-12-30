module

public import HarmonicMap.SixSphere.SelfMultiplierOperator
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Normalization of the spread multiplier

III.2B.3, (AX5), and III.4E.1 of `main.tex`. Scale the spread matrix
to squared Frobenius norm 24. When the spread vanishes, a fixed
trace-free diagonal gives the same zero weighted multiplier.
-/

open Metric Matrix
open scoped RealInnerProductSpace Matrix.Norms.Frobenius

public section

namespace HarmonicMap

local notation "𝔽" => EuclideanSpace ℝ (Fin (5 + 1))
local notation "𝕋" => sphere (0 : 𝔽) 1
local notation "𝕄" => Matrix (Fin 6) (Fin 6) ℝ

/-- Choose a normalized matrix for the quadratic term, including at zero spread. -/
theorem self_wj_normalize (S : 𝕄) (hs : Sᵀ = S) (ht : S.trace = 0) :
    ∃ T : 𝕄, Tᵀ = T ∧ T.trace = 0 ∧ ‖T‖ ^ 2 = 24 ∧
      ∀ η : 𝕋, (54 * ‖S‖) * ⟪(η : 𝔽), Matrix.toEuclideanLin T η⟫ =
        54 * (Real.sqrt 24 * ⟪(η : 𝔽), Matrix.toEuclideanLin S η⟫) := by
  by_cases hz : S = 0
  · subst S
    let d : Fin 6 → ℝ := ![2, 2, 2, -2, -2, -2]
    refine ⟨diagonal d, diagonal_transpose d, ?_, ?_, fun η => ?_⟩
    · rw [trace_diagonal]
      norm_num [Fin.sum_univ_succ, d]
    · rw [frobenius_norm_diagonal, PiLp.norm_sq_eq_of_L2]
      simp only [Real.norm_eq_abs, sq_abs]
      norm_num [Fin.sum_univ_succ, d]
    · simp
  have hn : ‖S‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  refine ⟨(Real.sqrt 24 / ‖S‖) • S, ?_, ?_, ?_, fun η => ?_⟩
  · rw [transpose_smul, hs]
  · rw [trace_smul, ht, smul_zero]
  · rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_pow, div_mul_cancel₀ _ hn,
      Real.sq_sqrt (by norm_num)]
  · rw [map_smul, LinearMap.smul_apply, real_inner_smul_right, mul_assoc,
      ← mul_assoc ‖S‖, mul_div_cancel₀ _ hn]

end HarmonicMap
